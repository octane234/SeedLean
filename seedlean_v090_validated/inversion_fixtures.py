"""Deterministic regression families, including context and conversion boundaries."""
import seedlean_inversion as inv
import seedlean_dependent as d
import seedlean_refine as r
import formal_model as m
from dependent_fixtures import N,Z,S,U,P,V,APP,PI,LAM,POLY,IDENT,IDTYPE,ALIAS,NEEDS_CONVERSION

def request(g,t,a):return dict(version=inv.VERSION,context=g,term=t,type=a)
def positive(per=5):
    yield 'sort',request((),P,U)
    yield 'nat',request((),N,U)
    yield 'zero',request((),Z,N)
    yield 'succ',request((),S,PI(N,N))
    yield 'var',request((V(0),U),V(0),V(1))
    yield 'outer',request((V(0),U),V(1),U)
    yield 'deep_var',request((N,V(0),U),V(1),V(2))
    yield 'pi',request((),IDTYPE,P)
    yield 'lam',request((),IDENT,IDTYPE)
    yield 'app',request((),APP(S,Z),N)
    yield 'dependent_app',request((),APP(POLY,N),PI(N,N))
    yield 'dependent_open',request((U,),APP(POLY,V(0)),PI(V(0),V(1)))
    yield 'converted_claim',request((),Z,ALIAS)
    for u in (0,1,2,5,17,99):
        t=('c','Nat.rec.'+str(u));yield 'rec_'+str(u),request((),t,d.primitive_type(t[1]))
    for seed,j,ty,t,_ in m.simple_vectors(per):
        a=m.embed_ty(ty);t=m.embed_term(t)
        yield f'{seed}_{j}_closed',request((),APP(APP(POLY,a),t),a)
        yield f'{seed}_{j}_open',request((a,),LAM(a,V(1)),PI(a,a))

def negative():
    yield 'bad_context',request((Z,),V(0),Z)
    yield 'open_context',request((V(0),),V(0),V(1))
    yield 'wrong_claim',request((),Z,U)
    yield 'bad_formation',request((),Z,Z)
    yield 'erased_bad_argument',request((),APP(LAM(N,Z),N),N)
    yield 'erased_open_argument',request((),APP(LAM(N,Z),V(0)),N)
    yield 'context_alias_mismatch',request((U,),V(0),N)
    yield 'unknown',request((),('c','badType'),N)
    yield 'application_nonfunction',request((),APP(Z,Z),N)
    yield 'conversion_source_boundary',request((),NEEDS_CONVERSION,N)
    yield 'illformed_pi',request((),PI(N,Z),U)
    yield 'illformed_lam',request((),LAM(Z,V(0)),PI(Z,Z))
    yield 'index_bool',request((N,),('v',True),N)
    yield 'sort_bool',request((),('s',True),U)
    yield 'wrong_version',dict(request((),Z,N),version='0.8.4')
    yield 'unknown_field',dict(request((),Z,N),extra=1)

def controls():
    count=conv=named=0
    for label,q in positive():
        try:out=inv.verify(r.canonical(q))
        except Exception as ex:raise AssertionError((label,str(ex))) from ex
        g,t,a=q['context'],q['term'],out['head_type']
        if t[0]=='v':
            i=t[1];assert a==m.named_lift(g[i],len(g)-i-1,i+1,0),label;named+=1
        if t[0]=='a':
            ft=d.exact_type({},g,t[1]);assert a==m.named_subst(ft[2],t[2],len(g),0),label;named+=1
        assert out['conversion_needed']==(label=='converted_claim'),label
        count+=1;conv+=out['conversion_needed']
    bad=0
    for label,q in negative():
        try:inv.verify(r.canonical(q))
        except (r.Abstain,r.Failure):bad+=1
        else:raise AssertionError('false accept '+label)
    return dict(positive=count,negative=bad,converted_claim=conv,independent_named=named)
if __name__=='__main__':
    print(controls())
