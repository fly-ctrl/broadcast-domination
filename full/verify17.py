"""Verify delta(3,3) >= 3/17. Only Python 3 standard library and shares.json."""
import json
from itertools import product
from pathlib import Path

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def validate(v,P):
    check(all(type(p) is list and len(p)==2 and all(type(x) is int for x in p)
              for p in [v]+P),'noninteger point')
    check(len(set(map(tuple,P)))==len(P),'duplicate point')

zero=(0,0)
def minus(p,q):
    return (p[0]-q[0],p[1]-q[1])
def dist(p,q=zero):
    return abs(p[0]-q[0])+abs(p[1]-q[1])
def diamond(r):
    return [(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if abs(i)+abs(j)<=r]

small=diamond(2)
large=diamond(4)
def ways():
    for a,b in product((1,-1),repeat=2):
        yield lambda p,a=a,b=b:(a*p[0],b*p[1])
        yield lambda p,a=a,b=b:(a*p[1],b*p[0])
sym=list(ways())

def prepare(data):
    unit=data['unit']
    check(type(unit)==int and unit>0, 'invalid scale')
    # The receiving vertex is at 0. Read a list of upper bounds on each
    # indicated tower's charge. Every bound also applies to supersets.
    share={p:[unit]*(1<<13) for p in small}
    code={p:1<<j for j,p in enumerate(small)}
    for v,P,w in data['share']:
        validate(v,P)
        v=tuple(v)
        check(type(w)==int and 0<=w<=unit and list(v) in P,'invalid charge')
        for g in sym:
            s=sum(code[p] for p in {g(u) for u in P})
            share[g(v)][s]=min(share[g(v)][s],w)
    for table in share.values():
        for s in range(1,1<<13):
            b=s
            while b:
                table[s]=min(table[s],table[s^(b&-b)])
                b &= b-1
    valid=0
    for s in range(1<<13):
        A=[p for p in small if s&code[p]]
        if sum(3-dist(p) for p in A)>=3:
            check(sum(share[p][s] for p in A)>=unit,('undercharged',A))
            valid+=1
    # An oriented edge from 0 to d sees ONLY the intersection of both
    # radius-four diamonds. Register all symmetries and reversed edges.
    transfers={}
    for vec,P,w in data['transfer']:
        validate(vec,P)
        check(type(w)==int,'noninteger transfer')
        for g in sym:
            d=g(vec)
            A=frozenset(g(p) for p in P)
            check(d!=zero and d in A and zero in A and
                  all(max(dist(p),dist(p,d))<=4 for p in A),'invalid lens')
            for shift,amount in ((zero,w),(d,-w)):
                u=minus(d,zero) if shift==zero else minus(zero,d)
                key=u,frozenset(minus(p,shift) for p in A)
                check(transfers.setdefault(key,amount)==amount,'ambiguous transfer')
    print('Receiver masks',valid,'directed transfer patterns',len(transfers))
    return unit,share,code,transfers

def supports():
    # Enumerate inclusion-minimal tower sets containing 0 that supply all
    # 13 nearby sites. When a site is deficient, branch on the first
    # further tower in the final set that contributes to that site.
    contrib={p:tuple(max(0,3-dist(p,x)) for x in small) for p in large}
    order=sorted(range(13),key=lambda i:-dist(small[i]))
    def search(P,available,receive):
        j=next((i for i in order if receive[i]<3),None)
        if j is None:
            if all(any(a<w+3 for a,w in zip(receive,contrib[p])) for p in P if p!=zero):
                yield P
            return
        choices=[p for p in available if contrib[p][j]]
        if sum(contrib[p][j] for p in choices)+receive[j]<3:
            return
        rem=available.copy()
        for p in choices:
            rem.remove(p)
            yield from search(P+[p],rem,tuple(a+b for a,b in zip(receive,contrib[p])))
    yield from search([zero],sorted(set(large)-{zero},key=lambda p:(dist(p),p)),contrib[zero])

def verify(data):
    unit,share,code,transfers=prepare(data)
    item={x:1<<i for i,x in enumerate(large)}
    def bits(P):
        return sum(item[x] for x in P)
    terms=[]
    for (v,P),w in transfers.items():
        must=bits(P)
        outside=bits(x for x in large if dist(x,v)<=4 and x not in P)
        terms.append((must,outside,w))
    look=[(share[minus(zero,p)],[(item[t],code[minus(t,p)]) for t in large if dist(t,p)<=2])
          for p in small]
    count=0
    roots=set()
    for P in supports():
        count+=1
        roots.add(min(bits(g(p) for p in P) for g in sym))
    print('Minimal supports',count,'up to symmetry',len(roots))
    check(count>0,'no supports')
    # Check extensions. Any extension increasing the total must switch on
    # a positive transfer or switch off an active negative one.
    seen=set()
    stack=list(roots)
    maximum=-10**100
    while stack:
        s=stack.pop()
        if s in seen:
            continue
        seen.add(s)
        load=sum(table[sum(i for b,i in pairs if b&s)] for table,pairs in look)
        actual=load
        upper=load
        activate=[]
        deactivate=0
        for req,avoid,w in terms:
            if s&avoid:
                continue
            if w>0:
                upper+=w
            if req&s==req:
                actual+=w
                if w<0:
                    deactivate |= avoid
            elif w>0:
                activate.append(s|req)
        if 3*actual>17*unit:
            raise ValueError(('overload',actual,[p for p in large if item[p]&s]))
        maximum=max(maximum,actual)
        if 3*upper>17*unit:
            stack.extend(activate)
            while deactivate:
                stack.append(s|(deactivate&-deactivate))
                deactivate &= deactivate-1
    print('Tested support or extension masks',len(seen),'maximum',maximum,'unit',unit)
    print('PASS 3*load <= 17*unit')

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('shares.json').read_text()))
