import copy,json,random,unittest
import canonical_audit as a
import canonical_formal_fixtures as f
import seedlean_canonical as c
import seedlean_refine as r

class Arithmetic(unittest.TestCase):
    def test_seeds(self):
        for seed,i,x,n in f.vectors():
            with self.subTest(seed=seed,i=i):
                out=c.normalize(x);self.assertEqual(out['value'],n)
                self.assertEqual(out['normal_form'],c.numeral(n));self.assertTrue(out['trace_verified'])
                self.assertEqual(out['trace_steps'],len(list(c.paths(x))))
    def test_zero_and_nested(self):
        z=('zero',);s=('succ',z)
        self.assertEqual(c.normalize(z)['trace_steps'],0)
        self.assertEqual(c.normalize(('add',('add',s,s),('add',s,s)))['value'],4)
    def test_equal_distinct(self):
        q=dict(version=c.VERSION,left=['add',['succ',['zero']],['zero']],right=['succ',['zero']])
        self.assertTrue(c.verify(json.dumps(q).encode())['equal'])
        q['right']=['zero'];self.assertFalse(c.verify(json.dumps(q).encode())['equal'])
    def test_bad_grammar(self):
        for x in (None,[],['zero',0],['succ'],['add',['zero']],['var',0],['cn','Nat.zero'],['zero',True]):
            with self.subTest(x=x),self.assertRaises(r.Failure):c.freeze(x)
    def test_deep_and_large(self):
        x=['zero']
        for _ in range(13):x=['succ',x]
        with self.assertRaises(r.Abstain):c.freeze(x)
        x=['zero']
        for _ in range(6):x=['add',x,x]
        with self.assertRaises(r.Abstain):c.freeze(x)
    def test_duplicate_json(self):
        with self.assertRaises(r.Failure):c.verify(b'{"version":"0.9.0","left":["zero"],"left":["zero"],"right":["zero"]}')
    def test_wrong_version(self):
        with self.assertRaises(r.Failure):c.verify(b'{"version":"0.8.9","left":["zero"],"right":["zero"]}')
    def test_extra_fields(self):
        with self.assertRaises(r.Failure):c.verify(b'{"version":"0.9.0","left":["zero"],"right":["zero"],"value":0}')
    def test_trace_reject(self):
        from unittest.mock import patch
        with patch.object(c.sub,'replay',return_value='wrong'):
            with self.assertRaises(r.Failure):c.normalize(('add',('zero',),('zero',)))

class Audit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.m,cls.st=a.verify_plan()
    def fake(self):
        # Synthetic parser test only. Never written as native evidence.
        sha='a'*64;rows=[];allax={}
        for st in self.st:
            lines=[];ax={}
            for name in st['expected']:
                if name.startswith('SEEDLEAN'):lines.append(name)
                else:lines.append(f"'{name}' does not depend on any axioms");ax[name]=[]
            o='\n'.join(lines)+'\n';allax.update(ax)
            rows.append(dict(name=st['name'],source_sha256=r.sha(st['source']),examples=st['examples'],
                prior_core_sha256=self.m['baseline_core_olean_sha256'],canonical_core_sha256=sha,
                returncode=0,elapsed_s=1.0,timeout_s=5,stdout_utf8=o,stderr_utf8='',
                stdout_sha256=r.sha(o.encode()),stderr_sha256=r.sha(b''),axioms=ax))
        return dict(plan=self.m,lean_version=a.prior.LEAN,lean_executable_sha256=sha,
            canonical_core_sha256=sha,stages=rows,axioms=allax,total_native_elapsed_s=float(len(rows)),**a.NATIVE_FIELDS)
    def test_frozen_counts(self):
        self.assertEqual(self.m['counts'],dict(baseline_theorems=352,baseline_examples=2223,new_theorem_candidates=28,new_examples=148))
        self.assertEqual(sum(st['examples'] for st in self.st),148)
    def test_parser_positive(self):
        self.assertEqual(a.evidence(self.fake(),self.m,self.st)['total_axiom_audits'],380)
    def test_mutations(self):
        for key,value in [('general_normalization','ACCEPT'),('canonical_core_sha256','b'*64),('total_native_elapsed_s',0)]:
            rec=self.fake();rec[key]=value
            with self.subTest(key=key),self.assertRaises(r.Failure):a.evidence(rec,self.m,self.st)
        rec=self.fake();rec['stages'].pop()
        with self.assertRaises(r.Failure):a.evidence(rec,self.m,self.st)
    def test_diagnostic_and_sorry(self):
        for line in ('X.lean:1:1: error: test','warning: test','sorryAx'):
            rec=self.fake();row=rec['stages'][0];row['stdout_utf8']+=line+'\n';row['stdout_sha256']=r.sha(row['stdout_utf8'].encode())
            with self.subTest(line=line),self.assertRaises(r.Failure):a.evidence(rec,self.m,self.st)
    def test_marker_only(self):
        rec=self.fake();row=rec['stages'][0];row['stdout_utf8']=a.MARKER+'\n';row['stdout_sha256']=r.sha(row['stdout_utf8'].encode())
        with self.assertRaises(r.Failure):a.evidence(rec,self.m,self.st)
if __name__=='__main__':unittest.main()
