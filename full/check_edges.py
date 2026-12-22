"""Integer proof of the boundary charge bound. No LP or numerical tolerances."""
import json
import sys
import runpy
from pathlib import Path

here=Path(__file__).resolve().parent
lib=runpy.run_path(str(here/'verify17.py'))
origin=(0,0)
dist,sub,check=(lib[k] for k in ('dist','minus','check'))
B=sorted(lib['large'],key=lambda p:(dist(p),p))
A=B[:13]

def turn(p):
    return p[1],p[0]
def flip(p):
    return -p[0],p[1]
def translate(p,c):
    return p[0]+c[0],p[1]+c[1]
def side_rules(rows):
    registered={}
    for y,p,mask,w in rows:
        d=tuple(p)
        check(type(y) is int and type(mask) is int and 0<mask<2**41 and
              type(w) is int and all(type(a) is int for a in d) and len(d)==2,'flow')
        S=frozenset(q for i,q in enumerate(B) if mask>>i&1)
        check(0<=y<=3 and 0<=y+d[1]<=3 and origin in S and d in S and
              d!=origin and all(dist(q,d)<=4 and q[1]+y>=0 for q in S),'side lens')
        for h,u,P,z in [(y,d,S,w),(y+d[1],sub(origin,d),[sub(q,d) for q in S],-w)]:
            for f in (lambda q:q,flip):
                key=h,f(u),frozenset(map(f,P))
                check(registered.setdefault(key,z)==z,'side transfer conflict')
    bank=[[] for _ in range(4)]
    for (y,d,P),w in registered.items():
        Q=frozenset(q for q in B if dist(q,d)<=4 and q not in P)
        bank[y].append((P,Q,w))
    print('Directed side keys',len(registered))
    return bank

def prices(cert):
    unit,interior,code,edges=lib['prepare'](json.loads((here/'shares.json').read_text()))
    factor=cert['factor']
    check(type(factor) is int and factor>0,'factor')
    aim=unit*factor
    levels=cert['levels']
    check(len(levels)==2 and all(type(x) is int for x in levels)
          and 20*levels[0]>=29*aim and 10*levels[1]>=21*aim,'levels')
    boundary={}
    for corner,mask,p,z in cert['prices']:
        check(type(corner) is int and corner in (0,1) and type(mask) is int
              and 0<mask<8192 and type(z) is int and z>0 and len(p)==2
              and all(type(a) is int for a in p),'row')
        pos=tuple(p)
        P={v for i,v in enumerate(A) if mask>>i&1}
        check(pos in P and all(x>=0 or not corner for x,y in P) and
              all(y>=0 for x,y in P),'outside boundary')
        for transform in (lambda v:v, turn if corner else flip):
            key=corner,frozenset(map(transform,P)),transform(pos)
            check(boundary.setdefault(key,z)==z,'ambiguous price')
    def charge(x,y,T,u):
        if min(x,y)>0:
            return factor*interior[u][sum(code[p] for p in T)]
        if x==0 and y!=0:
            T=frozenset(map(turn,T))
            u=turn(u)
        return boundary.get((int(x==y==0),T,u),0)
    for c in (0,1):
        points=[(x,y) for x,y in A if y>=0 and (not c or x>=0)]
        valid=0
        for m in range(1<<len(points)):
            P=frozenset(p for i,p in enumerate(points) if m>>i&1)
            if sum(3-dist(p) for p in P)<3:continue
            valid+=1
            for x,y in ([(0,0)] if c else [(5,0),(0,5)]):
                T=frozenset(map(turn,P)) if x==0 and y else P
                check(sum(charge(x,y,T,u) for u in T)>=levels[c],('undercharged',c,T))
        print('Corner' if c else 'Side','masks',valid,'weight',levels[c],'/',aim)
    rules=[(S,frozenset(p for p in B if dist(p,d)<=4 and p not in S),factor*z)
           for (d,S),z in edges.items()]
    return 17*aim//3,charge,rules,side_rules(cert['flow'])

def prove(c,cap,charge,original,bank):
    rules=original+bank[c[1]]
    if c[0]<=3:
        rules.extend((frozenset(map(turn,P)),frozenset(map(turn,Q)),w)
                     for P,Q,w in bank[c[0]])
    positions=[p for p in B if min(translate(c,p))>=0]
    # Use a different order from the certificate. Never assume monotone prices.
    order=[origin]+sorted(positions[1:],key=lambda p:(dist(p),-p[1],p[0]))
    bits={p:1<<i for i,p in enumerate(order)}
    def bits_of(S):
        return sum(bits[p] for p in S if p in bits)
    tables=[]
    for v in A:
        if v not in bits:continue
        choices=[p for p in order if dist(p,v)<=2]
        region=bits_of(choices)
        table={}
        for m in range(1,1<<len(choices),2):
            sites=[p for i,p in enumerate(choices) if m>>i&1]
            T=frozenset(sub(p,v) for p in sites)
            if sum(3-dist(p) for p in T)>=3:
                table[bits_of(sites)]=charge(*translate(v,c),T,sub(origin,v))
        bydepth={region:table}
        for k in reversed(choices[1:]):
            smaller={}
            for a,z in table.items():
                b=a & ~bits[k]
                smaller[b]=max(z,smaller.get(b,-1))
            table=smaller
            region^=bits[k]
            bydepth[region]=table
        region=bits_of(choices)
        table_at=[None]
        for j in range(1,len(order)+1):
            prefix=region & ((1<<j)-1)
            table_at.append((prefix,bydepth[prefix]))
        tables.append(table_at)
    flow=[(bits_of(P),bits_of(Q),w) for P,Q,w in rules if P<=bits.keys()]
    stack=[(1,1,flow,0)]
    accepted=discarded=count=0
    while stack:
        i,yes,rows,fixed=stack.pop()
        count+=1
        bound=fixed
        volume=1<<(len(order)-i)
        for a in tables:
            mask,lookup=a[i]
            z=lookup.get(mask & yes)
            if z is None:
                discarded+=volume
                break
            bound+=z
        else:
            remaining=[]
            known=(1<<i)-1
            for pos,no,w in rows:
                if pos&known&~yes or no&yes:continue
                if (pos|no)<=known:
                    bound+=w
                    fixed+=w
                else:
                    remaining.append((pos,no,w))
                    bound+=max(w,0)
            if bound<=cap:
                accepted+=volume
                continue
            if i==len(order):raise ArithmeticError(('overload',c,bound,cap,yes))
            stack.extend([(i+1,yes,remaining,fixed),(i+1,yes|(1<<i),remaining,fixed)])
    check(accepted and accepted+discarded==1<<(len(order)-1),'incomplete')
    print('Center',c,'nodes',count,'assignments',accepted+discarded)
if __name__=='__main__':
    file=Path(sys.argv[1]) if len(sys.argv)>1 else here/'edge.json'
    setup=prices(json.loads(file.read_text()))
    for location in [(6,y) for y in range(4)]+[(x,y) for y in range(4) for x in range(y+1)]:
        prove(location,*setup)
    print('PASS all boundary cases')
