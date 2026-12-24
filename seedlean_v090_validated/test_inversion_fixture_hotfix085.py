"""Synthetic checkpoint migration tests. No generated native evidence is retained."""
import json,tempfile,unittest,contextlib,io
from pathlib import Path
import inversion_audit_fixture_hotfix085 as h
import inversion_audit as base
import seedlean_refine as r

class FixtureHotfixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.old,cls.stages=h.ORIGINAL_PLAN();cls.new,cls.corrected=h.plan()
    def test_one_line_only(self):
        self.assertEqual(self.stages[:-1],self.corrected[:-1])
        self.assertEqual(self.corrected[-1]['source'],h.delta(self.stages[-1]['source']))
        self.assertEqual(self.old['stages'][:-1],self.new['stages'][:-1])
    def test_core_and_theorems_unchanged(self):
        self.assertEqual(self.old['counts'],self.new['counts'])
        self.assertEqual(self.stages[0],self.corrected[0])
        self.assertEqual(self.old['stages'][0],self.new['stages'][0])
    def test_explicit_declaration(self):
        self.assertIn(h.NEW,self.corrected[-1]['source'])
        self.assertNotIn(h.OLD,self.corrected[-1]['source'])
        self.assertEqual((h.H/h.CORRECTED_FULL).read_bytes(),h.delta((h.H/h.ORIGINAL_FULL).read_bytes()))
    def synthetic(self,state):
        # These are *only* synthetic unit-test structures in a temporary directory.
        # Neither an executable Lean binary nor any actual native output is claimed.
        state.mkdir();core=state/'BinderCore.olean';core.write_bytes(b'UNIT TEST ONLY - not a Lean module')
        module=base.filehash(core);oldmap=base.baseline()
        base.save(state/'identity.json',dict(plan=self.old,lean_version='Lean (version 4.36.0, synthetic unit test)',lean_executable_sha256='0'*64))
        for i,s in enumerate(self.stages):
            (state/(s['name']+'.lean')).write_bytes(s['source'])
            if i==43:break
            amap={};lines=[]
            for x in s['expected']:
                if x.startswith('SeedLeanFormal.'):
                    ax=oldmap.get(x,[]);amap[x]=ax
                    lines.append("'"+x+"' "+('depends on axioms: ['+', '.join(ax)+']' if ax else 'does not depend on any axioms'))
                else:lines.append(x)
            log='\n'.join(lines)+'\n'
            data=dict(name=s['name'],source_sha256=self.old['stages'][i]['source_sha256'],examples=s['examples'],
                core_olean_sha256=module,returncode=0,elapsed_s=1,timeout_s=100,stdout_sha256=r.sha(log.encode()),
                stderr_sha256=r.sha(b''),stdout_utf8=log,stderr_utf8='',axioms=amap)
            base.save(state/(s['name']+'.json'),data)
        (state/'attempts').mkdir();(state/'attempts'/'synthetic_failure.txt').write_text('test artifact only')
    def test_migrate_43(self):
        with tempfile.TemporaryDirectory() as td:
            src=Path(td)/'old';dst=Path(td)/'new';self.synthetic(src)
            old_hashes={str(f.relative_to(src)):base.filehash(f) for f in src.rglob('*') if f.is_file()}
            with contextlib.redirect_stdout(io.StringIO()):out=h.migrate(src,dst)
            self.assertEqual(out['migrated_stages'],43);self.assertEqual(out['pending_stages'],1)
            self.assertEqual(out['native_inversion_specification'],'UNVERIFIED')
            self.assertEqual(old_hashes,{str(f.relative_to(src)):base.filehash(f) for f in src.rglob('*') if f.is_file()})
            self.assertEqual(base.jsonload(dst/'identity.json')['plan'],self.new)
            for s in self.stages[:-1]:
                for ext in ('.lean','.json'):
                    self.assertEqual((src/(s['name']+ext)).read_bytes(),(dst/(s['name']+ext)).read_bytes())
            self.assertEqual((dst/'InversionBatch008.lean').read_bytes(),self.corrected[-1]['source'])
            self.assertFalse((dst/'InversionBatch008.json').exists())
            self.assertEqual((src/'BinderCore.olean').read_bytes(),(dst/'BinderCore.olean').read_bytes())
    def reject_mutation(self,mutate):
        with tempfile.TemporaryDirectory() as td:
            src=Path(td)/'old';dst=Path(td)/'new';self.synthetic(src);mutate(src)
            with self.assertRaises((r.Failure,r.Abstain)):h.migrate(src,dst)
            self.assertFalse(dst.exists())
    def test_missing_checkpoint(self):
        self.reject_mutation(lambda p:(p/'InversionBatch007.json').unlink())
    def test_core_mutation(self):
        self.reject_mutation(lambda p:(p/'BinderCore.olean').write_bytes(b'tampered'))
    def test_source_mutation(self):
        self.reject_mutation(lambda p:(p/'InversionBatch005.lean').write_bytes(b'tampered'))
    def test_final_source_mutation(self):
        self.reject_mutation(lambda p:(p/'InversionBatch008.lean').write_bytes(b'tampered'))
    def test_final_receipt_exists(self):
        self.reject_mutation(lambda p:(p/'InversionBatch008.json').write_bytes(b'{}'))
    def test_locked(self):
        self.reject_mutation(lambda p:(p/'running.lock').touch())
    def test_existing_destination(self):
        with tempfile.TemporaryDirectory() as td:
            src=Path(td)/'old';dst=Path(td)/'new';self.synthetic(src);dst.mkdir()
            with self.assertRaises(r.Failure):h.migrate(src,dst)
    def test_tampered_transcript(self):
        def mut(p):
            f=p/'InversionBatch007.json';x=base.jsonload(f);x['stdout_utf8']+='warning: synthetic\n'
            x['stdout_sha256']=r.sha(x['stdout_utf8'].encode());base.save(f,x)
        self.reject_mutation(mut)
