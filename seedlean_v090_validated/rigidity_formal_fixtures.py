"""Proof terms for explicit beta traces plus root iota witnesses."""
import rigidity_fixtures as fx
import seedlean_reduction as red
import seedlean_dependent as d
from reduction_formal_fixtures import raw,lt
def trace(t,paths,n):
    proof=f'(Reduces.refl {lt(t)})'
    for p in paths:
        proof=f'(Reduces.trans {proof} (Reduces.single {raw(t,p)}))'
        t=red.beta(t,p,n,d.Work())
    return t,proof
def groups():
    for seed,label,o,end in fx.vectors():
        a,b,n=o['left'],o['right'],o['ambient']
        u,pa=trace(a,o['left_paths'],n);v,pb=trace(b,o['right_paths'],n)
        assert u==v==end,(seed,label,u,v,end)
        join=f'⟨{lt(end)},{pa},{pb}⟩'
        yield f'-- {seed}/{label}\nexample : Join [] {lt(a)} {lt(b)} := {join}\n'.encode()
        if a[0]==b[0]=='p':
            aa,ab=a[1:];ba,bb=b[1:]
            yield (f'example : Conv [] {lt(aa)} {lt(ba)} ∧ Conv [] {lt(ab)} {lt(bb)} :=\n'
                   f'  join_pi_conversion [] {lt(aa)} {lt(ab)} {lt(ba)} {lt(bb)} {join}\n').encode()
    yield b'example : Join [] (recApp 1 natT zeroT succT zeroT) zeroT :=\n  raw_step_join [] _ _ (RawStep.iotaZero 1 natT zeroT succT)\n'
    yield b'example : Join [] (recApp 1 natT zeroT succT (.app succT zeroT)) (.app (.app succT zeroT) (recApp 1 natT zeroT succT zeroT)) :=\n  raw_step_join [] _ _ (RawStep.iotaSucc 1 natT zeroT succT zeroT)\n'
    yield 'example : ¬ Confluent invalidEnv := unchecked_not_confluent\n'.encode()
    yield 'example : ¬ Join [] (.pi natT natT) (.sort 1) := join_pi_sort_disjoint [] natT natT 1\n'.encode()
    yield 'example : ¬ Join [] (.sort 0) (.sort 1) := by\n  intro h\n  have eq := join_sort_rigid [] 0 1 h\n  cases eq\n'.encode()
