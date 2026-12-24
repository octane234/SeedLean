"""Generate explicit proof terms for the arithmetic library (no kernel access)."""
from pathlib import Path

def a(*x): return '('+' '.join(x)+')'
def bind(kind, bs, body):
    for n,t in reversed(bs): body=a(kind,n,t,body)
    return body

def p(bs,b): return bind('Pi',bs,b)
def l(bs,b): return bind('lam',bs,b)
N='Nat'; Z='Nat.zero'; S=lambda n:a('Nat.succ',n)
E=lambda x,y:a('Eq',N,x,y)
A=lambda x,y:a('add',x,y)
M=lambda x,y:a('mul',x,y)
R=lambda x:a('eq_refl',N,x)
SY=lambda x,y,h:a('eq_symm',N,x,y,h)
TR=lambda x,y,z,h,g:a('eq_trans',N,x,y,z,h,g)
C=lambda f,x,y,h:a('nat_congr',f,x,y,h)
rec=lambda u,P,z,s,n:a(f'Nat.rec.{u}',P,z,s,n)
lines=['; SeedLean v0.2 arithmetic, appended to the unchanged v0.1 demo.']
def decl(kind,name,bs,typ,body):
    lines.append(a(kind,name,p(bs,typ),l(bs,body)))
def th(name,bs,typ,body): decl('theorem',name,bs,typ,body)
def df(name,bs,typ,body): decl('def',name,bs,typ,body)
def ind(n, motive, base, step):
    return rec(0,l([('k',N)],motive('k')),base,l([('k',N),('ih',motive('k'))],step('k','ih')),n)
ns=[('m',N),('n',N)]
df('one',[],N,S(Z)); df('two',[],N,S('one'))
df('add',ns,N,rec(1,l([('k',N)],N),'m',l([('k',N),('r',N)],S('r')),'n'))
df('mul',ns,N,rec(1,l([('k',N)],N),Z,l([('k',N),('r',N)],A('r','m')),'n'))
df('pred',[('n',N)],N,rec(1,l([('k',N)],N),Z,l([('k',N),('r',N)],'k'),'n'))
df('IsZero',[('n',N)],'Prop',rec(1,l([('k',N)],'Prop'),p([('P','Prop'),('h','P')],'P'),l([('k',N),('r','Prop')],'False'),'n'))
th('nat_congr',[('f',p([('n',N)],N)),('x',N),('y',N),('h',E('x','y'))],E(a('f','x'),a('f','y')),a('h',l([('k',N)],E(a('f','x'),a('f','k'))),R(a('f','x'))))
th('zero_ne_succ',[('n',N),('h',E(Z,S('n')))],'False',a('h','IsZero',l([('P','Prop'),('v','P')],'v')))
th('succ_injective',ns+[('h',E(S('m'),S('n')))],E('m','n'),C('pred',S('m'),S('n'),'h'))
th('add_zero',[('m',N)],E(A('m',Z),'m'),R('m'))
th('add_succ',ns,E(A('m',S('n')),S(A('m','n'))),R(S(A('m','n'))))
th('zero_add',[('n',N)],E(A(Z,'n'),'n'),ind('n',lambda k:E(A(Z,k),k),R(Z),lambda k,h:C('Nat.succ',A(Z,k),k,h)))
th('succ_add',ns,E(A(S('m'),'n'),S(A('m','n'))),ind('n',lambda k:E(A(S('m'),k),S(A('m',k))),R(S('m')),lambda k,h:C('Nat.succ',A(S('m'),k),S(A('m',k)),h)))
th('add_comm',ns,E(A('m','n'),A('n','m')),ind('n',lambda k:E(A('m',k),A(k,'m')),SY(A(Z,'m'),'m',a('zero_add','m')),lambda k,h:TR(S(A('m',k)),S(A(k,'m')),A(S(k),'m'),C('Nat.succ',A('m',k),A(k,'m'),h),SY(A(S(k),'m'),S(A(k,'m')),a('succ_add',k,'m')))))
th('add_assoc',ns+[('q',N)],E(A(A('m','n'),'q'),A('m',A('n','q'))),ind('q',lambda k:E(A(A('m','n'),k),A('m',A('n',k))),R(A('m','n')),lambda k,h:C('Nat.succ',A(A('m','n'),k),A('m',A('n',k)),h)))
th('mul_zero',[('m',N)],E(M('m',Z),Z),R(Z))
th('mul_succ',ns,E(M('m',S('n')),A(M('m','n'),'m')),R(A(M('m','n'),'m')))
th('zero_mul',[('n',N)],E(M(Z,'n'),Z),ind('n',lambda k:E(M(Z,k),Z),R(Z),lambda k,h:h))
th('mul_one',[('m',N)],E(M('m','one'),'m'),a('zero_add','m'))
th('one_mul',[('n',N)],E(M('one','n'),'n'),ind('n',lambda k:E(M('one',k),k),R(Z),lambda k,h:C('Nat.succ',M('one',k),k,h)))
th('two_plus_two',[],E(A('two','two'),S(S(S(S(Z))))),R(S(S(S(S(Z))))))
th('two_times_two',[],E(M('two','two'),S(S(S(S(Z))))),R(S(S(S(S(Z))))))
# Recursive identity and genuinely dependent elimination into Sort 1.
df('dependent_identity',[('n',N)],N,rec(1,l([('k',N)],N),Z,l([('k',N),('r',N)],S('r')),'n'))
th('dependent_identity_correct',[('n',N)],E(a('dependent_identity','n'),'n'),ind('n',lambda k:E(a('dependent_identity',k),k),R(Z),lambda k,h:C('Nat.succ',a('dependent_identity',k),k,h)))
# Family zero = Nat, family (succ n) = Nat -> Nat; its codomain
# is a universe, so constructing the family uses Nat.rec.2.
df('NatFamily',[('n',N)],'(Sort 1)',rec(2,l([('k',N)],'(Sort 1)'),N,l([('k',N),('r','(Sort 1)')],p([('x',N)],N)),'n'))
df('family_witness',[('n',N)],a('NatFamily','n'),rec(1,'NatFamily',Z,l([('k',N),('r',a('NatFamily','k'))],l([('x',N)],'x')),'n'))
th('family_zero',[],E(a('family_witness',Z),Z),R(Z))
th('family_succ',[('n',N),('x',N)],E(a(a('family_witness',S('n')),'x'),'x'),R('x'))
if __name__=='__main__':
    here=Path(__file__).resolve().parent
    (here/'arithmetic.sl').write_bytes((here/'demo.sl').read_bytes()+('\n'+'\n'.join(lines)+'\n').encode())
