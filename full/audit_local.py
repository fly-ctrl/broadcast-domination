"""Second derivation of the finite inequalities, Sections 12--15.

No imports from the proof programs. Data geometry is rebuilt here. All
objectives are minimized, so receipts capped from above have reversed sign.
Strength 3 uses binary prefix tables. Strength 4 uses the separate C++ walk.
"""
from itertools import product, combinations, combinations_with_replacement
from pathlib import Path
import json
import subprocess
import sys

O = (0, 0)
def test(condition, detail):
    if not condition:
        raise ArithmeticError(detail)

def read(name):
    return json.loads(Path(__file__).with_name(name+'.json').read_text())

def plus(u, v):
    return u[0]+v[0], u[1]+v[1]
def neg(u):
    return -u[0], -u[1]
def norm(u):
    return abs(u[0]) + abs(u[1])
def dist(u, v):
    return norm(plus(u, neg(v)))
def ball(n):
    # Euclidean ordering within the diamond, with an asymmetric tie break.
    pts = [v for v in product(range(-n,n+1), repeat=2) if norm(v)<=n]
    return sorted(pts, key=lambda v:(v[0]**2+v[1]**2, v[0]+2*v[1], v[1]))
def array_order(n):
    return sorted(ball(n), key=lambda v:(norm(v), v))
def unmask(value, n):
    B = array_order(n)
    test(0 < value < 2**len(B), value)
    return [v for i,v in enumerate(B) if value>>i & 1]
def shape(u, P, n):
    u = tuple(u)
    S = frozenset(map(tuple, P))
    test(u in S and len(P)==len(S) and all(norm(v)<=n for v in S), (u,P))
    return u, S
def rot(v):
    return -v[1],v[0]
def flip(v):
    return -v[0],v[1]
def swap(v):
    return v[::-1]
def orbit(u, S, side=False):
    for _ in range(1 if side else 4):
        yield u, S
        yield flip(u), frozenset(map(flip,S))
        u, S = rot(u), frozenset(map(rot,S))
def put(entries, key, value):
    test(type(value) is int and abs(value)<10**8 and
         entries.setdefault(key, value)==value, key)

def transfers(rows, n, side=False):
    # Reverse geometrically before expanding reflections and rotations.
    table = {}
    for row in rows:
        depth, u, P, w = row if side else (None, *row)
        if side:
            P = unmask(P,4)
            test(0<=depth<=3 and 0<=depth+u[1]<=3 and
                 all(p[1]>=-depth for p in P), row)
        u, S = shape(u,P,n)
        test(u!=O and O in S and all(dist(u,p)<=n for p in S), row)
        for start,end,amount in [(O,u,w),(u,O,-w)]:
            D = None if not side else depth+start[1]
            L = frozenset(plus(p,neg(start)) for p in S)
            for v,A in orbit(plus(end,neg(start)),L,side):
                put(table,(D,v,A),amount)
    out = {}
    B = ball(n)
    for (D,v,A),amount in table.items():
        L = frozenset(p for p in B if dist(p,v)<=n)
        # Every actual adjustment has a cancelling partner.
        E = None if D is None else D+v[1]
        test(table[E,neg(v),frozenset(plus(p,neg(v)) for p in A)]==-amount,v)
        out.setdefault(D,[]).append((A,L-A,amount))
    return out

def make_prices():
    doc = read('shares')
    edge = read('edge')
    B = array_order(2)
    bit = {p:1<<i for i,p in enumerate(B)}
    U = doc['unit']
    J = edge['factor']*U
    test((U,J)==(29952,9884160), 'units')
    fees = {v:[U]*8192 for v in B}
    for u,P,w in doc['share']:
        test(type(w) is int and 0<=w<=U, w)
        for v,S in orbit(*shape(u,P,2)):
            base = sum(bit[p] for p in S)
            free = 8191-base
            a = free
            while True:
                fees[v][base+a] = min(fees[v][base+a], w)
                if a==0:
                    break
                a=(a-1)&free
    boundary = {}
    for c,m,u,w in edge['prices']:
        u,S = shape(u,unmask(m,2),2)
        fn = swap if c else flip
        test(c in (0,1) and w>0 and all(y>=0 and (not c or x>=0) for x,y in S),m)
        put(boundary,(c,u,m),w)
        put(boundary,(c,fn(u),sum(bit[fn(p)] for p in S)),w)
    # t=3. Four kinds of receivers: interior, side, corner, demand four.
    counts = [0]*4
    lower = [10**9]*3
    cost = {}
    for m in range(8192):
        S = [p for p in B if m & bit[p]]
        signal = sum(3-norm(p) for p in S)
        if signal<3:
            continue
        for k in range(4):
            if k==3 and signal<4:
                continue
            if k in (1,2) and any(y<0 or (k==2 and x<0) for x,y in S):
                continue
            counts[k] += 1
            if k==0:
                val = {u:fees[u][m] for u in S}
            elif k==3:
                val = {u:(2520*(3-norm(u))*(signal-4))//signal for u in S}
            else:
                val = {u:boundary.get((k-1,u,m),0) for u in S}
            total = sum(val.values())
            if k==3:
                test(total<=2520*(signal-4),m)
            else:
                lower[k] = min(lower[k],total)
            for u,w in val.items():
                cost[k,u,m] = (w if k==3 else -w, k>0 or total==U)
    test(counts[:3]==[8151,493,55] and lower[0]==U and
         lower[1:]==edge['levels'] and 20*lower[1]>=29*J and
         10*lower[2]>=21*J,(counts,lower))
    flow = transfers(doc['transfer'],4)[None]
    side = transfers(edge['flow'],4,True)
    other = read('waste34')
    demand4 = transfers(other['transfer'],4)[None]
    test((len(flow),sum(map(len,side.values())),len(demand4),other['unit'])
         ==(304,226,1040,2520),'flow')
    print('Receiver masks and minima',counts,lower)
    return cost, bit, flow, side, demand4

def strength3(data, r, loc=None):
    cost, bit, flow, side, demand4 = data
    factor = 330 if loc else 1
    cx,cy = loc if loc else (10,10)
    goal = 2520 if r==4 else -169728*factor
    B = [(x,y) for x,y in ball(4) if x>=-cx and y>=-cy]
    ix = {v:1<<i for i,v in enumerate(B)}
    full = 1<<len(B)
    tables = []
    for v in B:
        if norm(v)>2:
            continue
        x,y = plus(v,(cx,cy))
        k = 3 if r==4 else 2 if x==y==0 else 1 if x*y==0 else 0
        def rel(p):
            u = plus(p,neg(v))
            return swap(u) if k==1 and x==0 else u
        # Exact local truth table. For each prefix retain two minima,
        # unconditional and conditional on equality of this receiver.
        pts = [p for p in B if dist(p,v)<=2]
        masks = {1:bit[rel(O)]}
        for p in pts[1:]:
            masks.update({a+ix[p]:b+bit[rel(p)] for a,b in masks.items()})
        inf = 10**12
        tab = {}
        for a,b in masks.items():
            if (k,rel(O),b) in cost:
                w,eq = cost[k,rel(O),b]
                w *= factor if k==0 else 1
                tab[a] = (w,w if eq else inf)
        by_depth = [None]*len(B)
        region = sum(ix[p] for p in pts)
        for j in reversed(range(1,len(B)+1)):
            by_depth[j-1] = region,tab
            z = 1<<(j-1)
            if region&z:
                region -= z
                short = {}
                for a,(u,w) in tab.items():
                    b = a&region
                    y1,y2 = short.get(b,(inf,inf))
                    short[b] = min(u,y1),min(w,y2)
                tab = short
        tables.append(by_depth)
    # Merge identical events, including cancellations across different sides.
    rules = {}
    def add(rows, scale, f):
        for P,Q,w in rows:
            if not all(f(p) in ix for p in P):
                continue
            yes = sum(ix[f(p)] for p in P)
            no = sum(ix.get(f(q),0) for q in Q)
            h = (yes+no,yes)
            rules[h] = rules.get(h,0)-scale*w
    add(flow if r==3 else demand4,factor,lambda p:p)
    add(side.get(cx,[]),1,swap)
    add(side.get(cy,[]),1,lambda p:p)
    equal = set()
    weights = [0,0,0]
    nodes = 0
    def walk(depth, occupied, fixed, rows):
        nonlocal nodes
        nodes += 1
        stride = 1 << depth
        volume = full//stride
        lo = eq = fixed
        for layers in tables:
            area, values = layers[depth-1]
            pair = values.get(occupied&area)
            if pair is None:
                weights[0] += volume
                return
            lo += pair[0]
            eq += pair[1]
        live = []
        for area,want,w in rows:
            if (occupied^want)&area&(stride-1):
                continue
            if area<stride:
                fixed += w
                lo += w
                eq += w
            else:
                live.append((area,want,w))
                lo += min(w,0)
                eq += min(w,0)
        if lo>=goal and (loc or eq>goal):
            weights[1] += volume
        elif stride==full:
            test(not live and lo==eq==goal, ('violating star',loc,r,occupied,lo,eq))
            equal.add(frozenset(p for p in B if ix[p]&occupied))
            weights[2] += 1
        else:
            walk(depth+1,occupied+stride,fixed,live)
            walk(depth+1,occupied,fixed,live)
    walk(1,1,0,[(a,b,w) for (a,b),w in rules.items() if w])
    test(sum(weights)==full//2 and weights[2]==len(equal),'partition')
    print('t=3 r=%d' % r,loc or 'interior','nodes',nodes,'volumes',weights,flush=True)
    return equal, sum(weights)


def strength4(r, walk):
    C = read('waste43' if r==3 else 'waste')
    U = C['unit']
    c = C['scale']
    n = C['radius']
    test((U,c,n)==((60,4,6) if r==3 else (30,8,5)), 'parameters')
    B, R = ball(6), ball(3)
    amount = {p:4-norm(p) for p in R}
    exceptions = {}
    for u,P,w in C['payments']:
        for v,S in orbit(*shape(u,P,3)):
            test(r<sum(amount[p] for p in S)<=5 and w>=0,'override')
            put(exceptions,(v,S),w)
    def payment(p,S,s):
        if s<=r:
            return 0
        return exceptions.get((p,S),c*(U*amount[p]*(s-r)//s))
    number = 0
    for d in range(1,6):
        for P in combinations(R,d):
            s = sum(amount[x] for x in P)
            if r<s<=5:
                S = frozenset(P)
                number+=1
                total=0
                for p in P:
                    a=payment(p,S,s)
                    total+=a
                    # Test all immediate additions, whether special or regular.
                    for v in amount.keys()-S:
                        test(a<=payment(p,S|{v},s+amount[v]),(S,p,v))
                test(total<=240*(s-r),S)
    test(number==(4296 if r==3 else 3196),number)
    flow = transfers(C['flow'],n)[None]
    def word(S):
        test(set(S)<=set(B),S)
        return ''.join('1' if p in S else '0' for p in B)
    # The program sees just the 25 signal rows, special entries and DNF
    # events. All offsets in a payment row are relative to its receiver.
    lines=[str(r)]
    for v in R:
        lines.append(''.join(str(max(4-dist(p,v),0)) for p in B))
        subs = [word({plus(p,v) for p in S})+' '+str(w)
                for (u,S),w in exceptions.items() if u==neg(v)]
        lines.extend([str(len(subs)),*subs])
    lines.append(str(len(flow)))
    lines.extend(word(P)+' '+word(Q)+' '+str(w) for P,Q,w in flow)
    out = subprocess.run([walk], input='\n'.join(lines)+'\n', stdout=subprocess.PIPE,
                         text=True, check=True)
    stars=set()
    for line in out.stdout.splitlines():
        test(len(line)==85 and line[0]=='1' and not (set(line)-set('01')),line)
        S=frozenset(v for v,a in zip(B,line) if a=='1')
        test(S not in stars,'duplicate')
        stars.add(S)
    test(len(stars)==(17800 if r==3 else 1932), len(stars))
    return stars

def reference(stars,t,r):
    order = array_order(2*t-2)
    num = {p:1<<i for i,p in enumerate(order)}
    file = Path('stars%d%d.txt' % (t,r))
    masks = sorted(sum(num[p] for p in S) for S in stars)
    if file.exists():
        test(sorted(map(int,file.read_text().splitlines()))==masks, file)
        print('Matched the full list',file,len(stars))
    else:
        print('Stand-alone audit',t,r,len(stars),'stars')


def prune(stars, B):
    # For each displacement matching uses both zeroes and ones. Build
    # and discard one projection index at a time to keep memory bounded.
    keep = set(stars)
    for u in B-{O}:
        matches = {frozenset(plus(q,u) for q in T if plus(q,u) in B)
                   for T in stars if neg(u) in T}
        area = B & {plus(p,u) for p in B}
        keep = {S for S in keep if u not in S or S & area in matches}
    return keep

def candidates(stars, B):
    translated = {u:{T:frozenset(plus(u,p) for p in T) for T in stars if neg(u) in T}
                  for u in B}
    areas = {u:{plus(u,p) for p in B} for u in B}
    for S in stars:
        yield S,{u:[T for T,U in translated[u].items() if S&areas[u]==U&B]
                 for u in S-{O}}

def joint(stars, B):
    # Incrementally extend one partial board, rejecting contradictory bits.
    def grow(order, pos, on, off, assignment):
        if pos==len(order):
            yield assignment
            return
        u, choices = order[pos]
        for T in choices:
            yes = {plus(u,p) for p in T}
            no  = {plus(u,p) for p in B-T}
            if not (yes&off or no&on):
                yield from grow(order,pos+1,on|yes,off|no,{**assignment,u:T})
    return {S:list(grow(sorted(L.items(),key=lambda a:len(a[1])),0,S,B-S,{}))
            for S,L in candidates(stars,B)}

def seventeen(stars,B):
    stars = {S for S,rows in joint(stars,B).items() if rows}
    rows = joint(stars,B)
    test(len(stars)==12 and all(len(v)==1 for v in rows.values()),'joint')
    torus = list(product(range(17),repeat=2))
    models = set()
    for a,b,k in product((-1,1),(-4,4),range(17)):
        for m,n in ((a,b),(b,a)):
            models.add(frozenset((x,y) for x,y in torus if (m*x+n*y+k)%17 in (0,3,10)))
    def at(M,v):
        return frozenset((x,y) for x,y in B if ((x+v[0])%17,(y+v[1])%17) in M)
    centered = [M for M in models if O in M]
    test(len(models)==68 and len(centered)==12 and
         {at(M,O) for M in centered}==stars,'period-17 identification')
    for M in centered:
        P = at(M,O)
        test(rows[P][0]=={u:at(M,u) for u in P-{O}},'propagation')
        two = {plus(u,p) for u in P for p in at(M,u)}
        test(set(ball(3))<={plus(u,p) for u in two for p in ball(2)},'stability')
    print('Reconstructed 68 models, 12 centered stars and their two-step reach')

def nine(stars,B):
    links = joint(stars,B)
    base={(0,0),(0,3),(1,4),(2,1),(3,2),(3,5),(4,4),(5,1)}
    def at(u):
        return frozenset((x,y) for x,y in B if ((x+u[0])%6,(y+u[1])%6) in base)
    diag = {at(v) for v in base}
    test(len(diag)==8 and diag=={S for S in stars if any(abs(x)==abs(y)==1 for x,y in S)},'6-torus')
    for v in product(range(6),repeat=2):
        S=at(v)
        test(sum(max(3-norm(p),0) for p in S)>=4,v)
        if v in base:
            test(links[S]==[{u:at(plus(v,u)) for u in S-{O}}],'forced torus')
    for S in stars:
        test(links[S] and sorted(map(norm,S))[:2]==[0,2] and
             sum(norm(p)==2 for p in S)==1 and all(min(dist(u,p) for p in S)<=2
             for u in ball(3)), 'spacing or reach')
    axial=stars-diag
    def gaps(S,s):
        return {0,1,2}-{(x+y*s)%3 for x,y in S}
    F = {s:{S for S in axial if len(gaps(S,s))==1} for s in [1,-1]}
    test(F[1]|F[-1]==axial and len(F[1])==len(F[-1])==8, 'axial')
    for s in F:
        for S in F[s]:
            test(all(x+s*y!=0 for x,y in S-{O}),S)
            ok = 0
            for A in links[S]:
                if S not in F[-s]:
                    for t in (-3,3):
                        v = t, -s*t
                        test(any({z.get(plus(v,neg(u))) for z in links[T]}=={S}
                                 for u,T in A.items()),'forced copies')
                if set(A.values())<=F[s]:
                    ok+=1
                    test(all({(a+x+s*y)%3 for a in gaps(T,s)}==gaps(S,s)
                             for (x,y),T in A.items()),'phase')
            test(ok,'family absent')
    # Test all offsets in one 6-square, so each residue of the quotient
    # of order 18 occurs twice. Allow four steps in either direction.
    tests = 0
    for S,T in product(F[1]-F[-1],F[-1]-F[1]):
        bad = {u for u in ball(8) if any((p in S)!=(plus(p,neg(u)) in T)
                                         for p in B if dist(p,u)<=4)}
        for x,y in product(range(6),repeat=2):
            test(any((x+3*i+3*j,y+3*i-3*j) in bad
                     for i,j in product(range(-4,5),repeat=2)),(x,y))
            tests+=1
    for a,b,c,x,h in product(range(2),range(2),range(2),range(3),range(3)):
        tower = {(p,k-p) for j,w,bit in [(-1,1-a-b,a),(0,0,b),(1,b+c-1,c)]
                 for d in (-1,1) for p in range(-2,5) if (p-w-d*bit)%3==0
                 for k in (3*j+d,)}
        test(sum(max(0,3-dist((x,h-x),u)) for u in tower)>=4,(a,b,c,x,h))
    print('Reconstructed 8 deterministic and 12 axial stars,',tests,'crossing tests')

def chains(stars, B, r):
    # Enumerate nearby vectors directly using the two integer generators.
    f = {}
    for s in (1,-1):
        a,b = (3,2) if r==3 else (3,1)
        f[frozenset((a*i-b*j,s*(b*i+a*j)) for i,j in product(range(-6,7),repeat=2)
                    if (a*i-b*j,s*(b*i+a*j)) in B)] = s
        if r==4:
            for c,d in product(range(2),repeat=2):
                bits = {-1:c,0:0,1:d}
                S = frozenset((x,y) for x,y in B if not (x-s*y)%5
                              and x%2==bits[(x-s*y)//5])
                f[S] = 2*s
    test(set(f)==stars, 'lattice or chain type')
    for S,L in candidates(stars,B):
        test(all(opts and {f[T] for T in opts}=={f[S]} for opts in L.values()),'direction')
    if r==4:
        for a,b,x,h in product((0,1),(0,1),(0,1),range(5)):
            T={(u,u-5*k) for k,bit in [(0,a),(1,b)] for u in range(-3,5) if u%2==bit}
            test(sum(max(0,4-dist((x,x-h),p)) for p in T)>=4,(a,b,x,h))
    print('Reconstructed',len(f),'strength-four stars and directions')

def main():
    data=make_prices()
    for t,r,counts in [(3,3,[849,104,34,24]), (3,4,[738,44,20]),
                       (4,3,[17800,32,2]), (4,4,[1932,34,10])]:
        if t==3:
            stars,size = strength3(data,r)
        else:
            stars = strength4(r,sys.argv[1])
        reference(stars,t,r)
        B = set(ball(2*t-2))
        test(len(stars)==counts[0],(t,r))
        for count in counts[1:]:
            stars=prune(stars,B)
            test(len(stars)==count,(t,r,len(stars)))
        print('Simultaneous counts',counts,flush=True)
        if t==4:
            chains(stars,B,r)
        elif r==3:
            seventeen(stars,B)
        else:
            nine(stars,B)
    volume = sum(strength3(data,3,loc)[1]
                 for loc in combinations_with_replacement(range(5),2) if loc!=(4,4))
    test(volume==935399276544, 'boundary volume')
    print('PASS local inequalities, overlaps and boundary cases',volume)

if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('usage: python3 -I -B audit_local.py ./audit_walk')
    main()

