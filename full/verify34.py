"""Strength 3, demand 4. Integer check and local equality classification."""
from pathlib import Path
import json,sys,runpy
from itertools import product

here=Path(__file__).resolve().parent
O=(0,0)
def dist(a,b=O):
    return abs(a[0]-b[0])+abs(a[1]-b[1])
def sub(a,b):
    return a[0]-b[0],a[1]-b[1]
def require(b,reason):
    if not b:raise ValueError(reason)
B=sorted(((x,y) for x,y in product(range(-4,5),repeat=2) if abs(x)+abs(y)<=4),
         key=lambda p:(dist(p),p[1],-p[0]))
bits={p:1<<i for i,p in enumerate(B)}
def mask(points):
    return sum(bits[p] for p in points)
def shifts(data):
    rules={}
    for point,sites,w in data:
        require(type(w)==int and all(type(p)==list and len(p)==2 and
                all(type(a)==int for a in p) for p in [point]+sites),'row syntax')
        u=tuple(point)
        T=set(map(tuple,sites))
        require(u!=O and O in T and u in T and len(T)==len(sites)
                and all(dist(p)<=4 and dist(p,u)<=4 for p in T),'invalid lens')
        for i,a,b in product(range(2),(1,-1),(1,-1)):
            def g(p):
                return a*p[i],b*p[1-i]
            for d,v,c in [(O,u,-w),(u,sub(O,u),w)]:
                tower=g(v)
                A=mask(g(sub(p,d)) for p in T)
                D=mask(p for p in B if dist(p,tower)<=4)
                require(rules.setdefault((tower,D,A),c)==c,'inconsistent amount')
    return [(D,A,c) for (_,D,A),c in rules.items()]

def verify(cert):
    unit=cert['unit']
    require(type(unit)==int and unit>0,'scale')
    edges=shifts(cert['transfer'])
    print('Unit',unit,'directed transfer keys',len(edges))
    tables=[]
    for y in B[:13]:
        options=[(bits[p],3-dist(p,y)) for p in B if dist(p,y)<3]
        a=3-dist(y)
        # (remaining signal if all unknown sites are occupied, fixed signal).
        # For each prefix its supply cannot be below max(4, fixed signal).
        data=[]
        for i in range(1,42):
            fixed=[(b,s) for b,s in options if b<1<<i]
            key=sum(b for b,s in fixed)
            spare=sum(s for b,s in options if b>=1<<i)
            if i==1 or data[-1][0]!=key:
                table={0:0}
                for b,s in fixed:
                    table.update({m|b:x+s for m,x in table.items()})
                tab={m:unit*a*(max(x,4)-4)//max(x,4)
                     for m,x in table.items() if x+spare>=4 and m&1}
            data.append((key,tab))
        tables.append(data)
    todo=[(1,1,0,edges)]
    eq=set()
    good=bad=nodes=0
    while todo:
        n,yes,cost,terms=todo.pop()
        nodes+=1
        lo=cost
        for table in tables:
            k,tab=table[n-1]
            z=tab.get(k&yes)
            if z is None:
                bad+=1<<(41-n)
                break
            lo+=z
        else:
            rest=[]
            known=(1<<n)-1
            for D,A,c in terms:
                if (yes^A)&D&known:continue
                if D<=known:
                    cost+=c
                    lo+=c
                else:
                    lo+=min(0,c)
                    rest.append((D,A,c))
            if lo>unit:
                good+=1<<(41-n)
            elif n==41:
                require(lo==unit and not rest,('insufficient excess',yes,lo,unit))
                eq.add(frozenset(p for p in B if bits[p]&yes))
            else:
                todo.extend([(n+1,yes,cost,rest),(n+1,yes|(1<<n),cost,rest)])
    require(bad+good+len(eq)==1<<40,'incomplete')
    print('Nodes',nodes,'locally excluded',bad,'strict lower bound subcube volume',good)
    print('PASS 2^40 assignments. Equality stars',len(eq))
    return eq

def classify(stars):
    lib=runpy.run_path(str(here/'rigidity.py'))
    pairs=lib['neighbor_lists']
    tuples=lib['tuples']
    for count in [44,20]:
        stars={P for P,L in pairs(stars).items() if all(L.values())}
        require(len(stars)==count,'pair count')
        print('After overlap test',len(stars))
    legal={P:[dict(zip(L,t)) for t in tuples(P,L)] for P,L in pairs(stars).items()}
    for P in stars:
        require(legal[P] and min(dist(p) for p in P-{O})==2 and
                sum(dist(p)==2 for p in P)==1,'missing partner')
        require(all(any(dist(p,q)<=2 for q in P) for p in B if dist(p)<=3),
                'connectivity')
    diag={P for P in stars if any(abs(x)==abs(y)==1 for x,y in P)}
    base={(0,0),(0,3),(1,4),(2,1),(3,2),(3,5),(4,4),(5,1)}
    def star(u):
        return frozenset((x,y) for x,y in B if ((u[0]+x)%6,(u[1]+y)%6) in base)
    require({star(u) for u in base}==diag and len(diag)==8,'diagonal models')
    for u in product(range(6),repeat=2):
        require(sum(3-dist(p) for p in star(u) if dist(p)<=2)>=4,'torus coverage')
    for u in base:
        P=star(u)
        row={v:star((u[0]+v[0],u[1]+v[1])) for v in P-{O}}
        require(legal[P]==[row],'diagonal propagation')
    print('PASS 6 x 6 model and eight deterministic stars')
    axial=stars-diag
    def missing(P,s):
        return {0,1,2}-{(x+s*y)%3 for x,y in P}
    family={s:{P for P in axial if len(missing(P,s))==1} for s in (-1,1)}
    require(family[1]|family[-1]==axial and all(len(T)==8 for T in family.values()),
            'axial split')
    for s,F in family.items():
        for P in F:
            require(all(x+s*y for x,y in P-{O}),'same-line spacing')
            rows=[r for r in legal[P] if set(r.values())<=F]
            require(bool(rows),'empty family')
            for r in rows:
                for (x,y),R in r.items():
                    require({(t+x+s*y)%3 for t in missing(R,s)}==missing(P,s),
                            'residue mismatch')
        for P in F-family[-s]:
            for sign in (-1,1):
                h=(sign*3,-sign*s*3)
                for r in legal[P]:
                    require(any(all(q.get(sub(h,p))==P for q in legal[T])
                                for p,T in r.items()),'string propagation')
    # One displacement between centers on the two forced strings must
    # contradict an occupied/vacant bit, or assign two stars to a tower.
    def conflict(P,R,v):
        return v==O or any((p in P)!=(sub(p,v) in R)
                           for p in B if dist(p,v)<=4)
    tests=0
    for P,R,x,y in product(family[1]-family[-1],family[-1]-family[1],range(3),range(6)):
        require(any(conflict(P,R,(x+3*i-3*j,y+3*i+3*j))
                    for i,j in product(range(-3,4),repeat=2)),'compatible crossing')
        tests+=1
    print('PASS both axial families and',tests,'string conflicts')
    cases=0
    for a,b,c in product(range(2),repeat=3):
        levels={-1:(1-a-b,a),0:(0,b),1:(b+c-1,c)}
        def tower(x,y):
            j=(x+y+1)//3
            if x+y==3*j:return False
            t,h=levels[j]
            return (x-t-(x+y-3*j)*h)%3==0
        for x,k in product(range(3),repeat=2):
            y=k-x
            sig=sum(3-dist((i,j)) for i,j in B[:13] if tower(x+i,y+j))
            require(sig>=4,('layer test',a,b,c,x,y,sig))
            cases+=1
    print('PASS',cases,'layer cases')

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else here/'waste34.json'
    tight=verify(json.loads(path.read_text()))
    if len(sys.argv)>2:
        ref=sorted(B,key=lambda p:(dist(p),p))
        other=[int(m) for m in Path(sys.argv[2]).read_text().splitlines()]
        actual=[sum(1<<i for i,p in enumerate(ref) if p in S) for S in tight]
        require(sorted(actual)==sorted(other),'equality list mismatch')
        print('PASS same equality stars as the C++ partition')
    classify(tight)
