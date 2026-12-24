"""Deterministic dependent exact-inference controls, shared with Lean generator."""
import random
import seedlean as s
import formal_model as model
import seedlean_dependent as d
import seedlean_refine as r

N,Z,S=d.N,d.Z,d.S
P=('s',0); U=('s',1)
V=lambda i: ('v',i)
PI=lambda a,b: ('p',a,b)
LAM=lambda a,b: ('l',a,b)
APP=lambda a,b: ('a',a,b)
POLY=LAM(U,LAM(V(0),V(0)))
IDENT=LAM(P,LAM(V(0),V(0)))
IDTYPE=PI(P,PI(V(0),V(1)))
ALIAS=APP(LAM(U,V(0)),N)
NEEDS_CONVERSION=APP(LAM(ALIAS,V(0)),Z)

def inference_cases():
    """(label, env, fuel, ctx, subject, expected). None is exact fragment failure."""
    yield 'identity',{},101,(),IDENT,IDTYPE
    yield 'polymorphic_identity',{},101,(),POLY,PI(U,PI(V(0),V(1)))
    yield 'dependent_pi',{},101,(),PI(U,PI(V(0),V(1))),('s',2)
    yield 'impredicative_pi',{},101,(),IDTYPE,P
    yield 'instantiate_type',{},101,(),APP(POLY,N),PI(N,N)
    yield 'instantiate_value',{},101,(),APP(APP(POLY,N),Z),N
    yield 'tail_context_inner',{},101,(V(0),U),V(0),V(1)
    yield 'tail_context_outer',{},101,(V(0),U),V(1),U
    yield 'same_depth_nat',{},101,(N,),V(0),N
    yield 'same_depth_universe',{},101,(U,),V(0),U
    yield 'scoped_but_not_welltyped_context',{},101,(Z,),V(0),Z
    yield 'dependent_outer_subst',{},101,(U,),APP(POLY,V(0)),PI(V(0),V(1))
    yield 'primitive_rec_u0',{},101,(),('c','Nat.rec.0'),d.primitive_type('Nat.rec.0')
    yield 'primitive_rec_u2',{},101,(),('c','Nat.rec.2'),d.primitive_type('Nat.rec.2')
    yield 'conversion_needed',{},101,(),NEEDS_CONVERSION,None
    yield 'nonfunction',{},101,(),APP(Z,Z),None
    yield 'wrong_domain',{},101,(),APP(S,N),None
    yield 'unknown_constant',{},101,(),('c','missing'),None
    yield 'fuel_zero',{},0,(),Z,None
    yield 'fuel_too_small',{},1,(),APP(S,Z),None
    yield 'fuel_exact',{},2,(),APP(S,Z),N
    yield 'prefix_const_before',{},101,(),('c','base'),None
    yield 'prefix_const_after',{'base':s.Decl('def',N,Z)},101,(),('c','base'),N
    for seed,j,ty,term,wrong in model.simple_vectors(8):
        a=model.embed_ty(ty); t=model.embed_term(term)
        # Explicit type argument forces dependent substitution into a codomain.
        yield f'poly_{seed}_{j}',{},101,(),APP(APP(POLY,a),t),a

def admissions():
    yield 'identity_decl',{},101,'identity',s.Decl('theorem',IDTYPE,IDENT),True
    yield 'polymorphic_decl',{},101,'poly',s.Decl('def',PI(U,PI(V(0),V(1))),POLY),True
    yield 'nat_decl',{},101,'base',s.Decl('def',N,Z),True
    yield 'nonprop_theorem',{},101,'bad',s.Decl('theorem',N,Z),False
    yield 'false_type',{},101,'bad',s.Decl('def',N,U),False
    yield 'conversion_only_decl',{},101,'alias_use',s.Decl('def',N,NEEDS_CONVERSION),False
    yield 'fuel_failure',{},1,'identity',s.Decl('theorem',IDTYPE,IDENT),False
    yield 'missing_prefix',{},101,'use',s.Decl('def',N,('c','base')),False
    yield 'valid_prefix',{'base':s.Decl('def',N,Z)},101,'use',s.Decl('def',N,('c','base')),True
    yield 'duplicate_prefix',{'base':s.Decl('def',N,Z)},101,'base',s.Decl('def',N,Z),False
