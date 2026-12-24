import copy,json,unittest
import seedlean_subject as s
import seedlean_refine as r
import seedlean_dependent as d
import subject_fixtures as f
import subject_audit as a
import iota_audit as old
class SubjectTests(unittest.TestCase):
    def test_all_positive(self):
        for label,q,end in f.positive():
            with self.subTest(label=label):
                o=s.verify(r.canonical(q))
                self.assertEqual(o['term'],end);self.assertEqual(o['certificate'],'DUAL_ACCEPT')
                self.assertEqual(s.verify(r.canonical(q),compact=True),{k:v for k,v in o.items() if k not in ('term','type')})
    def test_all_negative(self):
        for label,q in f.negative():
            with self.subTest(label=label):
                with self.assertRaises((r.Failure,r.Abstain)):s.verify(r.canonical(q))
    def test_rule_coverage(self):
        kinds=set()
        for _,q,_ in f.positive():
            kinds.update(s.verify(r.canonical(q))['rules'])
        self.assertEqual(kinds,{'beta','iota_zero','iota_succ'})
    def test_wrong_iota_target(self):
        _,q,end=next((l,q,e) for l,q,e in f.positive() if 'succ_open' in l)
        with self.assertRaises(r.Failure):s.replay(q['term'],f.Z,(),len(q['context']),d.Work())
    def test_changed_sibling(self):
        _,q,end=next((l,q,e) for l,q,e in f.positive() if l=='beta_app_argument')
        with self.assertRaises(r.Failure):s.replay(q['term'],('a',f.Z,end[2]),(1,),0,d.Work())
    def test_budget(self):
        _,q,_=next(f.positive())
        with self.assertRaises(r.Abstain):s.verify(r.canonical(q),limit=1)
    def test_unknown_request_key(self):
        _,q,_=next(f.positive())
        with self.assertRaises(r.Failure):s.verify(r.canonical(dict(q,assume_sound=True)))
    def test_duplicate_key(self):
        with self.assertRaises(r.Failure):s.verify(b'{"version":"0.8.9","version":"0.8.9"}')
    def test_native_plan(self):
        m,st=a.verify_plan();self.assertEqual(len(st),9);self.assertEqual(sum(x['examples'] for x in st),80)
        self.assertEqual(m['counts']['new_theorem_candidates'],28)
    def test_partial_receipt_rejected(self):
        m,st=a.verify_plan()
        with self.assertRaises(r.Failure):a.evidence({'plan':m,'stages':[]},m,st)
    def test_native_log_adversarial(self):
        m,st=a.verify_plan();expected=st[0]['expected']
        text='\n'.join([f"'{n}' does not depend on any axioms" for n in expected[:-1]]+[expected[-1]]).encode()
        # Parser unit test only; fabricated text is never a native receipt.
        self.assertEqual(len(old.parse_log(0,text,b'',expected)),28)
        for rc,o,e in [(1,text,b''),(0,text,b'error: broken'),(0,text,b'warning: broken'),
                       (0,text.replace(b'does not depend on any axioms',b'depends on axioms: [sorryAx]',1),b''),
                       (0,text.replace(b'does not depend on any axioms',b'depends on axioms: [inventedAxiom]',1),b''),
                       (0,text+b'\n'+expected[-1].encode(),b''),(0,b'',b'')]:
            with self.subTest(rc=rc,o=o[:20],e=e):
                with self.assertRaises(r.Failure):old.parse_log(rc,o,e,expected)
    def test_unknown_axiom_unverified(self):
        self.assertEqual(a.check()['native_subject_specification'],'UNVERIFIED')
if __name__=='__main__':unittest.main()
