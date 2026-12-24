#!/usr/bin/env python3
"""SeedLean 0.5.1: compact replay receipts and scoped incremental elaboration.
All semantic claims are relative to the existing finite frontend; external meaning
is not certified. No proof admission is bypassed. Standard library only.
"""
import argparse, hashlib, json, os, struct, sys, tempfile, shutil, zlib
from pathlib import Path
from dataclasses import asdict
import seedlean as s
import seedlean_dag as dag
import seedlean_elab as e
import seedlean_meta as meta
VERSION='0.5.1'; MAGIC=b'SLP1'; PROFILE='seedlean-provenance-v1'
MAX_PACKED=16_000_000; MAX_RAW=16_000_000
R=e.require; B=e.bound; H=e.objhash; C=e.canonical
KEYS=('profile','implementation_sha256','source_sha256','scope','limits','kernel_profile','core_sha256','dag_sha256','semantic_status','external_obligations')
FIELDS=('name','kind','span_chars','source_slice_sha256','declaration_sha256','implicit_prefix','elaboration_work','kernel_work','statement_sha256')

def intern(values,hashfn=H):
    table={}; ids=[]
    for v in values:
        h=hashfn(v)
        R(h not in table or C(table[h])==C(v),'content-address collision')
        table[h]=v; ids.append(h)
    keys=sorted(table); lookup={h:i for i,h in enumerate(keys)}
    return [[h,table[h]] for h in keys],[lookup[h] for h in ids]

def compact_object(r):
    R(type(r) is dict,'invalid receipt')
    rows=r['records']; B(len(rows)<=4096,'receipt declaration limit')
    # Each block carries its SHA256 address; references are integer indices.
    blocks,refs=intern([x['decisions'] for x in rows]); names=sorted({n for x in rows for n in x['direct_dependencies']}); ni={n:i for i,n in enumerate(names)}
    out=[]; prior={}
    prefix=H([r['profile'],r['scope'],r['limits']]); R(r['scope_sha256']==H(r['scope']),'scope digest')
    for x,i in zip(rows,refs):
        R(x['context_prefix_sha256']==prefix,'prefix digest')
        R(set(x)==set(FIELDS[:-1])|{'context_prefix_sha256','direct_dependencies','decisions'}|({'statement_sha256'} if x['kind']=='theorem' else set()),'record fields')
        deps=x['direct_dependencies']; R(all(v==prior.get(n,'kernel-primitive:'+r['kernel_profile']) for n,v in deps.items()),'dependency digest')
        out.append([x.get(k) for k in FIELDS]+[[ni[n] for n in sorted(deps)],i])
        prior[x['name']]=x['declaration_sha256']; prefix=H([prefix,x['declaration_sha256'],x['implicit_prefix']])
    R(set(r)==set(KEYS)|{'scope_sha256','records'},'receipt fields')
    return [PROFILE,[r[k] for k in KEYS],names,blocks,out]

def expand_object(o):
    R(type(o) is list and len(o)==5 and o[0]==PROFILE,'compact profile')
    _,header,names,blocks,rows=o
    R(type(header) is list and len(header)==len(KEYS),'header fields'); r=dict(zip(KEYS,header))
    R(type(names) is list and all(type(n) is str for n in names) and names==sorted(set(names)),'dependency dictionary')
    R(type(blocks) is list and type(rows) is list,'receipt tables'); B(len(rows)<=4096 and len(blocks)<=4096,'receipt table limit')
    R(r['profile']==e.PROFILE and r['kernel_profile']==s.NAT_PROFILE,'frontend or kernel profile')
    prev=''; values=[]; block_sizes=[]
    for item in blocks:
        R(type(item) is list and len(item)==2,'block shape'); h,v=item
        R(type(h) is str and h>prev and H(v)==h and type(v) is list,'block address or order'); prev=h; values.append(v); block_sizes.append(len(C(v)))
    r['scope_sha256']=H(r['scope']); prefix=H([r['profile'],r['scope'],r['limits']]); prior={}; expanded=[]; charge=len(C(r))+32
    name_sizes=[len(C(n)) for n in names]
    def index(i,seq):
        R(type(i) is int and 0<=i<len(seq),'dictionary index'); return seq[i]
    for row in rows:
        R(type(row) is list and len(row)==len(FIELDS)+2,'row shape')
        x=dict(zip(FIELDS,row)); depids,di=row[-2:]; R(type(depids) is list and all(type(i) is int for i in depids) and depids==sorted(set(depids)),'dependency indices')
        if x['kind']!='theorem': R(x.pop('statement_sha256') is None,'unexpected statement hash')
        for key in ('source_slice_sha256','declaration_sha256'):
            h=x[key]; R(type(h) is str and len(h)==64 and all(c in '0123456789abcdef' for c in h),'invalid digest field')
        # Charge expansion before materializing repeated dictionary entries.
        charge+=len(C(x))+index(di,block_sizes)+sum(index(i,name_sizes)+len(s.NAT_PROFILE)+100 for i in depids)+256
        B(charge<=MAX_RAW,'expanded receipt budget')
        x['direct_dependencies']={n:prior.get(n,'kernel-primitive:'+r['kernel_profile']) for n in (index(i,names) for i in depids)}
        x['decisions']=index(di,values); x['context_prefix_sha256']=prefix; n=x['name']; R(type(n) is str and n not in prior,'duplicate record')
        prior[n]=x['declaration_sha256']; prefix=H([prefix,x['declaration_sha256'],x['implicit_prefix']]); expanded.append(x)
    r['records']=expanded
    R(C(compact_object(r))==C(o),'noncanonical or unused dictionary entries')
    return r

def pack_receipt(r):
    raw=C(compact_object(r)); B(len(raw)<=MAX_RAW,'compact raw bytes'); out=MAGIC+struct.pack('>I',len(raw))+hashlib.sha256(raw).digest()+zlib.compress(raw,9)
    B(len(out)<=MAX_PACKED,'compact bytes'); return out

def unpack_receipt(blob,max_raw=MAX_RAW):
    B(len(blob)<=MAX_PACKED,'compact bytes'); R(len(blob)>=40 and blob[:4]==MAGIC,'compact magic')
    n=struct.unpack('>I',blob[4:8])[0]; B(n<=min(max_raw,MAX_RAW),'compact expansion budget')
    try:
        z=zlib.decompressobj(); raw=z.decompress(blob[40:],n+1)
    except zlib.error as exc: raise s.Reject('invalid compressed receipt') from exc
    R(len(raw)==n and z.eof and not z.unused_data and not z.unconsumed_tail,'compressed size or trailing bytes')
    R(hashlib.sha256(raw).digest()==blob[8:40],'receipt integrity'); o=e.parse_json(raw); R(C(o)==raw,'noncanonical receipt JSON')
    r=expand_object(o); B(len(C(r))<=MAX_RAW,'expanded receipt bytes'); return r

def commit(row,previous):
    deps=[]
    for n in sorted(row['direct_dependencies']):
        if n in previous: deps.append([n,previous[n]])
        else:
            R(s.primitive(n),'unknown dependency '+n); deps.append([n,s.NAT_PROFILE])
    return H([PROFILE,row['declaration_sha256'],row['implicit_prefix'],deps])

def candidate_context(scope,previous):
    return H([[n,previous[n] if n in previous else s.NAT_PROFILE] for n in scope['candidates'] if n in previous or n in ('Prop','Type') or s.primitive(n)])

def search_sensitive(row): return any(x['rule'] in ('assumption','implicit') for x in row['decisions'])

def evidence(r):
    previous={}; out={}
    for row in r['records']:
        n=row['name']; dep=commit(row,previous); sensitivity=search_sensitive(row)
        search=candidate_context(r['scope'],previous) if sensitivity else None
        # Content address is independent of source position and unrelated prefix.
        out[n]=(dep,search,H([row['source_slice_sha256'],dep,search,row['decisions'],row['elaboration_work'],row['kernel_work'],r['limits'],r['implementation_sha256']]))
        previous[n]=dep
    return out

class Session:
    """Process-local, replay-validated parent. Not a serialized trust token.
    Public callers in the same Python process are trusted not to mutate internals.
    CLI always replays the parent before incremental reuse.
    """
    def __init__(self,raw,scope=None,lim=e.Limits(),bundle=None):
        self.lim=lim; self.scope=e.scope_normalize(scope)
        if bundle is None: self.core,self.blob,self.receipt=e.compile_source(raw,self.scope,lim)
        else:
            self.core,self.blob,self.receipt=bundle
            e.verify_bundle(raw,self.scope,lim,self.core,self.blob,self.receipt)
        self.entries=dict(dag.decode(self.blob)[0]); self.ev=evidence(self.receipt)
    def revise(self,raw,scope=None,lim=None):
        lim=self.lim if lim is None else lim; scope=e.scope_normalize(self.scope if scope is None else scope)
        B(len(raw)<=lim.max_bytes,'source byte limit'); text=raw.decode('utf-8'); el=e.Elaborator(lim,scope)
        prefix=H([e.PROFILE,scope,asdict(lim)]); records=[]; prior={}; hashes={}; decisions=[]; old={r['name']:r for r in self.receipt['records']}
        same_contract=lim==self.lim and self.receipt['implementation_sha256']==e.implementation_hashes()
        try:
            for kind,n,bs,ty,val,start,end in e.Parser(text,lim).declarations():
                sh=e.digest(text[start:end].encode()); r=old.get(n); reason='new declaration'
                reuse=False
                if r is not None:
                    reason='source changed'
                    if r['source_slice_sha256']==sh and r['kind']==kind:
                        reason='resource/implementation contract changed'
                        if same_contract:
                            reason='dependency changed or removed'
                            if all(s.primitive(x) or x in prior for x in r['direct_dependencies']) and commit(r,prior)==self.ev[n][0]:
                                reason='candidate context changed'
                                if not search_sensitive(r) or candidate_context(scope,prior)==self.ev[n][1]: reuse=True; reason='unchanged scoped evidence'
                if reuse:
                    before=el.k.total_steps; el.k.add(n,self.entries[n]); kw=el.k.total_steps-before
                    R(kw==r['kernel_work'],'reused admission work mismatch'); ew=r['elaboration_work']; el.total+=ew+kw
                    B(el.total<=lim.max_total_work,'total logical work limit'); el.signatures[n]=r['implicit_prefix']; events=r['decisions']
                else:
                    ew,kw=el.declaration(kind,n,bs,ty,val); events=el.events
                d=el.k.env[n]; dh=H([n,d.kind,d.typ,d.value]); deps=sorted(s.dependencies(d.typ)|s.dependencies(d.value))
                row={'name':n,'kind':kind,'span_chars':[start,end],'source_slice_sha256':sh,'context_prefix_sha256':prefix,'declaration_sha256':dh,'direct_dependencies':{x:hashes.get(x,'kernel-primitive:'+s.NAT_PROFILE) for x in deps},'implicit_prefix':el.signatures[n],'elaboration_work':ew,'kernel_work':kw,'decisions':events}
                if kind=='theorem': row['statement_sha256']=s.statement_digest(el.k,n)
                records.append(row); prior[n]=commit(row,prior); hashes[n]=dh; prefix=H([prefix,dh,el.signatures[n]])
                decisions.append({'name':n,'reused':reuse,'reason':reason,'elaboration_work_avoided':ew if reuse else 0})
            for n in scope['candidates']: R(n in ('Prop','Type') or n in el.k.env or s.primitive(n),'scope candidate never declared: '+n)
            blob,q=dag.pack(el.k); R(q.env==el.k.env,'independent kernel replay mismatch')
            core=''.join(f'({d.kind} {n} {s.pretty(d.typ)} {s.pretty(d.value)})\n' for n,d in el.k.env.items()).encode()
            B(max(len(core),len(blob))<=lim.max_receipt_bytes,'certificate output limit')
            receipt={'profile':e.PROFILE,'implementation_sha256':e.implementation_hashes(),'source_sha256':e.digest(raw),'scope':scope,'scope_sha256':H(scope),'limits':asdict(lim),'kernel_profile':s.NAT_PROFILE,'core_sha256':e.digest(core),'dag_sha256':e.digest(blob),'records':records,'semantic_status':'mechanical-and-frontend-replay-only','external_obligations':[{'obligation':x,'status':'UNVERIFIED'} for x in scope['obligations']]}
            B(len(C(receipt))<=lim.max_receipt_bytes,'receipt size limit')
            new_ev=evidence(receipt)
            for item in decisions:
                n=item['name']; item['old_evidence_sha256']=self.ev[n][2] if n in self.ev else None; item['new_evidence_sha256']=new_ev[n][2]
            return (core,blob,receipt),{'records':decisions,'removed':sorted(set(old)-set(prior)),'reused':sum(x['reused'] for x in decisions),'reelaborated':sum(not x['reused'] for x in decisions),'elaboration_work_avoided':sum(x['elaboration_work_avoided'] for x in decisions),'kernel_admission_work':el.k.total_steps,'charged_total_work':el.total}
        except (RecursionError,MemoryError) as exc: raise e.Abstain(type(exc).__name__) from exc
        except s.Reject as exc:
            if e.resource_error(exc): raise e.Abstain(str(exc)) from exc
            raise

def checked_env(blob,lim=e.Limits()): return dag.admit(dag.decode(blob)[0],steps=lim.steps)

def alternatives(k,target,candidates,max_candidates=128,max_trials=128):
    """Retain explicit closed theorem alternatives, not automatic tactic choices."""
    R(target in k.env and k.env[target].kind=='theorem','unknown target theorem')
    R(type(candidates) is list and all(type(n) is str for n in candidates),'candidate list'); B(len(candidates)<=max_candidates and len(candidates)<=max_trials,'alternative candidate budget')
    R(len(set(candidates))==len(candidates) and target not in candidates,'duplicate/self candidate')
    goal=k.env[target].typ; rows=[]
    for n in sorted(candidates):
        if n not in k.env or k.env[n].kind!='theorem': rows.append({'name':n,'status':'UNAVAILABLE'}); continue
        k.budget=s.Budget(k.steps)
        try: k.check(s.const(n),goal)
        except s.Reject as exc:
            if e.resource_error(exc): raise e.Abstain(str(exc)) from exc
            rows.append({'name':n,'status':'INCOMPATIBLE'}); continue
        # Include proof bodies and transitive dependencies of both witness and goal.
        closure=sorted(s.closure(k,[n]+list(s.dependencies(goal))));
        if target in closure: rows.append({'name':n,'status':'DEPENDS_ON_TARGET'}); continue
        dh=H([[x,k.env[x].kind,k.env[x].typ,k.env[x].value] for x in closure]); rows.append({'name':n,'status':'CHECKED','evidence_sha256':dh,'dependencies':closure})
    return {'target':target,'target_statement_sha256':s.statement_digest(k,target),'alternatives':rows,'external_meaning':'UNVERIFIED'}

def compare_alternatives(old,new,target,candidates):
    a=alternatives(old,target,candidates); b=alternatives(new,target,candidates); before={r['name']:r for r in a['alternatives']}
    rows=[]
    for r in b['alternatives']:
        prev=before[r['name']]; status='NOT_AVAILABLE'
        if r['status']=='CHECKED':
            status='SURVIVES' if prev['status']=='CHECKED' and prev['evidence_sha256']==r['evidence_sha256'] and a['target_statement_sha256']==b['target_statement_sha256'] else 'REVALIDATED'
        elif prev['status']=='CHECKED': status='LOST'
        rows.append({'name':r['name'],'transition':status,'old':prev,'new':r})
    return {'target':target,'old_statement':a['target_statement_sha256'],'new_statement':b['target_statement_sha256'],'rows':rows,'external_meaning':'UNVERIFIED'}

def transport(k,c):
    """Check the two directional bridges and formal implication, then compose."""
    keys={'intended_h','formal_h','formal_c','intended_c','forward','formal','backward'}
    R(type(c) is dict and set(c)==keys and all(type(n) is str and n in k.env for n in c.values()),'transport fields or declaration names')
    ih,fh,fc,ic=(s.const(c[x]) for x in ('intended_h','formal_h','formal_c','intended_c'))
    k.budget=s.Budget(k.steps)
    for t in (ih,fh,fc,ic): R(k.sort_of(t,())==0,'transport endpoint must be a proposition')
    a,b,d=(s.const(c[x]) for x in ('forward','formal','backward'))
    for name,t,src,dst in zip(('forward','formal','backward'),(a,b,d),(ih,fh,fc),(fh,fc,ic)):
        R(k.env[c[name]].kind=='theorem','transport bridge must be a theorem'); k.check(t,s.pi(src,dst))
    result=s.lam(ih,s.app(d,s.app(b,s.app(a,s.var(0))))); goal=s.pi(ih,ic); k.check(result,goal)
    closure=sorted(s.closure(k,c.values())); seal=H([[n,k.env[n].kind,k.env[n].typ,k.env[n].value] for n in closure])
    return {'contract':c,'status':'FORMAL_TRANSPORT_CHECKED','dependency_sha256':seal,'contract_sha256':H([PROFILE,c,seal]),'dependencies':closure,'composed_type':s.pretty(goal),'composed_proof':s.pretty(result),'external_intended_meaning':'UNVERIFIED'}

def repair(portfolio,edges,retained=None,max_features=16):
    R(type(portfolio) is list and all(type(x) is str for x in portfolio),'portfolio list'); R(type(edges) is list and all(type(x) is list and all(type(y) is str for y in x) for x in edges),'conflict edges')
    B(len(edges)<=4096 and sum(map(len,edges))<=65536,'conflict input budget'); p=set(portfolio)
    if retained is not None:
        R(type(retained) is list and all(type(x) is str for x in retained),'retained list'); p &= set(retained)
    residual=e.residual_conflicts(p,edges); universe=sorted(set().union(*residual)); B(len(universe)<=max_features<=16,'repair feature budget')
    masks=[sum(1<<universe.index(v) for v in edge) for edge in residual]; repairs=[]; work=0
    # A hitting set is inclusion-minimal iff deleting any one member breaks coverage.
    for mask in range(1<<len(universe)):
        work+=len(masks); B(work<=4_000_000,'repair work budget')
        if not all(mask&m for m in masks): continue
        minimal=True
        for i in range(len(universe)):
            if mask&(1<<i):
                work+=len(masks); B(work<=4_000_000,'repair work budget')
                if all((mask^(1<<i))&m for m in masks): minimal=False; break
        if minimal: repairs.append([v for i,v in enumerate(universe) if mask&(1<<i)])
    return {'surviving_portfolio':sorted(p),'residual_edges':sorted(map(sorted,residual)),'minimal_repairs':sorted(map(sorted,repairs)),'feasible':bool(repairs),'model':'SUPPLIED_CONFLICT_FAMILY_ONLY'}

def write_bundle(out,bundle,report=None):
    core,blob,r=bundle; out=Path(out); R(not out.exists(),'output already exists'); packed=pack_receipt(r); R(C(unpack_receipt(packed))==C(r),'receipt roundtrip mismatch'); tmp=Path(tempfile.mkdtemp(prefix='.seedlean-',dir=out.parent))
    try:
        (tmp/'certificate.sl').write_bytes(core); (tmp/'certificate.sld').write_bytes(blob); (tmp/'receipt.slp').write_bytes(packed)
        if report is not None: (tmp/'revision.json').write_bytes(C(report)+b'\n')
        os.rename(tmp,out)
    finally:
        if tmp.exists(): shutil.rmtree(tmp)

def read_bundle(path):
    p=Path(path); core=e.read_bounded(p/'certificate.sl',MAX_RAW); blob=e.read_bounded(p/'certificate.sld',MAX_RAW)
    r=unpack_receipt(e.read_bounded(p/'receipt.slp',MAX_PACKED)) if (p/'receipt.slp').exists() else e.parse_json(e.read_bounded(p/'receipt.json',MAX_RAW))
    return core,blob,r

def scopefile(path): return e.parse_json(e.read_bounded(path,65536)) if path else None

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--version',action='version',version=VERSION); sp=p.add_subparsers(dest='cmd',required=True)
    for mode in ('compile','verify','revise'):
        q=sp.add_parser(mode); q.add_argument('source'); q.add_argument('--scope'); q.add_argument('--steps',type=int,default=e.Limits.steps); q.add_argument('--max-trials',type=int,default=e.Limits.max_trials)
        if mode=='verify': q.add_argument('bundle'); q.add_argument('--mode',choices=['full','disk','auto'],default='auto')
        else: q.add_argument('-o','--output',required=True)
        if mode=='revise': q.add_argument('old_source'); q.add_argument('old_bundle'); q.add_argument('--old-scope'); q.add_argument('--audit',action='store_true')
    q=sp.add_parser('inspect'); q.add_argument('receipt')
    q=sp.add_parser('expand'); q.add_argument('receipt'); q.add_argument('-o','--output',required=True)
    q=sp.add_parser('repair'); q.add_argument('model')
    q=sp.add_parser('alternatives'); q.add_argument('certificate'); q.add_argument('target'); q.add_argument('candidates',nargs='+')
    q=sp.add_parser('compare-alternatives'); q.add_argument('old_certificate'); q.add_argument('certificate'); q.add_argument('target'); q.add_argument('candidates',nargs='+')
    q=sp.add_parser('transport'); q.add_argument('certificate'); q.add_argument('contract')
    a=p.parse_args(argv)
    try:
        if a.cmd=='inspect':
            r=unpack_receipt(e.read_bounded(a.receipt,MAX_PACKED)); print(json.dumps({'status':'STRUCTURE_ONLY_NOT_REPLAYED','records':{n:{'dependency_sha256':v[0],'candidate_context_sha256':v[1],'evidence_sha256':v[2]} for n,v in evidence(r).items()}},indent=2)); return 0
        if a.cmd=='expand':
            r=unpack_receipt(e.read_bounded(a.receipt,MAX_PACKED));
            with open(a.output,'xb') as f: f.write(C(r)+b'\n')
            return 0
        if a.cmd=='repair':
            m=scopefile(a.model); print(json.dumps(repair(m['portfolio'],m['edges'],m.get('retained')),indent=2)); return 0
        if a.cmd=='compare-alternatives':
            old=checked_env(e.read_bounded(a.old_certificate,MAX_RAW)); new=checked_env(e.read_bounded(a.certificate,MAX_RAW)); print(json.dumps(compare_alternatives(old,new,a.target,a.candidates),indent=2)); return 0
        if a.cmd in ('alternatives','transport'):
            k=checked_env(e.read_bounded(a.certificate,MAX_RAW)); result=alternatives(k,a.target,a.candidates) if a.cmd=='alternatives' else transport(k,scopefile(a.contract)); print(json.dumps(result,indent=2)); return 0
        lim=e.Limits(steps=a.steps,max_trials=a.max_trials); R(min(a.steps,a.max_trials)>0,'positive limits required'); raw=e.read_bounded(a.source,lim.max_bytes); scope=scopefile(a.scope)
        if a.cmd=='compile':
            bundle=e.compile_source(raw,scope,lim); write_bundle(a.output,bundle)
        elif a.cmd=='verify':
            bundle=read_bundle(a.bundle); core,blob,r=bundle; e.verify_bundle(raw,scope,lim,core,blob,r)
            pins={x['name']:x['statement_sha256'] for x in r['records'] if 'statement_sha256' in x}
            with tempfile.TemporaryDirectory() as td:
                path=Path(td)/'checked.sld'; path.write_bytes(blob); meta.verify(path,mode=a.mode,pins=pins)
        else:
            old=read_bundle(a.old_bundle); oldlim=e.Limits(**old[2]['limits']); parent=Session(e.read_bounded(a.old_source,oldlim.max_bytes),scopefile(a.old_scope),oldlim,old)
            bundle,report=parent.revise(raw,e.scope_normalize(scope),lim)
            if a.audit:
                fresh=e.compile_source(raw,scope,lim); R(bundle[:2]==fresh[:2] and C(bundle[2])==C(fresh[2]),'fresh elaboration audit mismatch')
            report['parent_replayed']=True; report['fresh_audit']=a.audit; write_bundle(a.output,bundle,report); print(json.dumps(report,sort_keys=True))
        r=bundle[2]; print(f'ACCEPT: {len(r["records"])} declarations; {sum(x["kind"]=="theorem" for x in r["records"])} theorems; external intended meaning UNVERIFIED'); return 0
    except e.Stale as exc: print('STALE:',exc,file=sys.stderr); return 3
    except (e.Abstain,MemoryError,RecursionError) as exc: print('ABSTAIN:',exc,file=sys.stderr); return 2
    except (s.Reject,OSError,UnicodeError,ValueError,TypeError,KeyError,IndexError,AttributeError) as exc:
        if isinstance(exc,meta.Exhausted) or e.resource_error(exc): print('ABSTAIN:',exc,file=sys.stderr); return 2
        print('REJECT:',exc,file=sys.stderr); return 1
if __name__=='__main__': sys.exit(main())
