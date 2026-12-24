"""Independent one-step sequential oracle, finite and scope-checked.
Traverses named syntax; does not call the parallel recognizer or development.
"""
import itertools,re
import formal_model as m
import seedlean_refine as r
import seedlean_reduction as red
REC=re.compile(r'Nat\.rec\.(0|[1-9][0-9]{0,3})\Z')
def steps(t,g,n,w):
    names=m.Names(itertools.count(n));ctx=tuple(range(n))
    def root(x):
        if x[0]=='c' and x[1] in g:
            yield m.to_named(g[x[1]],(),names)
        if x[0]!='a':return
        f,a=x[1:]
        if f[0]=='l':
            yield m.replace(f[3],f[1],a)
        head=x;args=[]
        while head[0]=='a':
            w.tick();args.append(head[2]);head=head[1]
        if len(args)==4 and head[0]=='c' and REC.fullmatch(head[1]):
            k,s,z,p=args
            if k==('c','Nat.zero'):yield z
            elif k[0]=='a' and k[1]==('c','Nat.succ'):
                pred=k[2];rec=head
                for v in (p,z,s,pred):rec=('a',rec,v)
                yield ('a',('a',s,pred),rec)
    def walk(x):
        w.tick()
        yield from root(x)
        if x[0]=='a':
            for a in walk(x[1]):yield ('a',a,x[2])
            for b in walk(x[2]):yield ('a',x[1],b)
        elif x[0] in ('l','p'):
            for a in walk(x[2]):yield (x[0],x[1],a,x[3])
            for b in walk(x[3]):yield (x[0],x[1],x[2],b)
    out=set()
    for y in walk(m.to_named(t,ctx,names)):
        # For tests only, bounded finite oracle.
        todo=[y];count=0
        while todo:
            v=todo.pop();w.tick();count+=1;r.cap(count<=r.MAX_EXPANDED,'raw oracle expansion')
            if v[0]=='a':todo.extend(v[1:])
            if v[0] in ('p','l'):todo.extend(v[2:])
        q=m.from_named(y,ctx);red.size_and_uses(q,w);r.need(m.scoped(q,n),'raw oracle scope')
        out.add(q);r.cap(len(out)<=128,'raw oracle outcomes')
    return out
