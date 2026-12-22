"""Integer excess certificate for strength four, demand three or four. Standard Python 3."""
from itertools import product
from pathlib import Path
import json
import sys

def need(ok,reason):
    if not ok: raise ValueError(reason)

def validate(v,P,w):
    need(type(w) is int and all(type(p) is list and len(p)==2 and
         all(type(x) is int for x in p) for p in [v]+P),'noninteger row')
    need(len(set(map(tuple,P)))==len(P),'duplicate point')

O = (0,0)
def diff(p,q):
    return p[0]-q[0],p[1]-q[1]
def norm(p):
    return abs(p[0])+abs(p[1])
def ball(k):
    return sorted(((x,y) for x,y in product(range(-k,k+1),repeat=2)
                   if abs(x)+abs(y)<=k), key=lambda p: (norm(p),p))
def actions():
    for i,j in product((-1,1),repeat=2):
        yield lambda x,i=i,j=j:(i*x[0],j*x[1])
        yield lambda x,i=i,j=j:(i*x[1],j*x[0])

small = ball(3)
large = ball(6)
code = {p:1<<i for i,p in enumerate(small)}
bit = {p:1<<i for i,p in enumerate(large)}
def compile_data(doc):
    S,U = doc['scale'],doc['unit']
    radius = doc['radius']
    need(all(type(i) is int for i in (U,S,radius)) and
         (U,S,radius) in [(30,8,5),(60,4,6)],'scale')
    demand = 9-radius
    print('Demand',demand)
    exceptions = {}
    for v,P,w in doc['payments']:
        validate(v,P,w)
        T = set(map(tuple,P))
        need(type(w)==int and tuple(v) in T and T<=set(small)
             and demand<sum(4-norm(p) for p in T)<=5,'receiver row')
        for g in actions():
            h = (g(v),sum(code[g(p)] for p in T))
            need(exceptions.setdefault(h,w)==w,'payment conflict')
    # For each tower, contributions at total signal >= 6 are nondecreasing.
    # Bound each special value by the smallest such contribution.
    base = {p:[0 if s<=demand else S*(U*(4-norm(p))*(s-demand)//s)
               for s in range(45)] for p in small}
    checked = 0
    def inspect(k,rest,z,present):
        nonlocal checked
        if not rest:
            total = 0
            for p in present:
                w = exceptions.get((p,z),base[p][signal])
                if signal==4:
                    for q in small:
                        if norm(q)==3 and q not in present:
                            need(w<=exceptions.get((p,z|code[q]),base[p][5]),
                                 'nonmonotone extension')
                need(0<=w<=min(base[p][6:]),'nonmonotone payment')
                total+=w
            need(total<=U*S*(signal-demand),'receiver overspent')
            checked+=1
            return
        for i in range(k,len(small)):
            p = small[i]
            if 4-norm(p)<=rest:
                inspect(i+1,rest-4+norm(p),z|code[p],present+[p])
    for signal in range(demand+1,6):
        inspect(0,signal,0,[])
    # Expand oriented transfers. A rule can be used only on its exact lens.
    rules = {}
    anchors = []
    for v,P,w in doc['flow']:
        validate(v,P,w)
        v = tuple(v)
        T = set(map(tuple,P))
        need(v!=O and v in T and O in T and type(w)==int and w!=0 and
             all(max(norm(p),norm(diff(p,v)),norm(v))<=radius for p in T),'bad lens')
        for u,X,c in [(v,T,w),(diff(O,v),{diff(p,v) for p in T},-w)]:
            for g in actions():
                b = g(u)
                yes = sum(bit[g(p)] for p in X)
                no = sum(bit[p] for p in large if norm(p)<=radius and norm(diff(p,b))<=radius)^yes
                entry = b,yes,no
                need(rules.setdefault(entry,c)==c,'transfer conflict')
            if c<0:
                # One image suffices, as the rules contain every image.
                anchors.append((yes,no))
    print('Small signal masks',checked,'exceptions',len(exceptions),'oriented rules',len(rules),flush=True)
    return demand,base,exceptions,[(a,b,c,w) for (a,b,c),w in rules.items()],anchors

def verify(doc):
    demand,base,exceptions,rules,anchors = compile_data(doc)
    goal = 240*(5 if demand==3 else 4)
    # All rules at one displacement refer to the same intersection.
    # With no negative terms to consider we only need to look up the
    # actual positive terms at already occupied displacements.
    positives = {}
    for u,a,b,w in rules:
        if w>0:
            region,table = positives.setdefault(bit[u],(a|b,{}))
            need(region==a|b,'inconsistent lens')
            table[a]=(w,b)
    # Work at a tower at 0. Each record lists the receiver, supplied signal
    # and the entire mask change when a single new tower is installed.
    updates = {}
    possible = [[] for _ in small]
    for v in large:
        updates[bit[v]] = []
        for i,y in enumerate(small):
            p = diff(v,y)
            if p in code:
                updates[bit[v]].append((i,4-norm(p),code[p]))
                possible[i].append(bit[v])
    amounts = [0]*25
    masks = [0]*25
    at = [diff(O,p) for p in small]
    normal = [base[p] for p in at]
    remap = [{mask:w for (v,mask),w in exceptions.items() if v==p} for p in at]
    def change(b,sign):
        for i,w,x in updates[b]:
            amounts[i]+=sign*w
            masks[i]^=x
    nodes = leaves = 0
    def branch(yes,no,ordinary,available):
        nonlocal nodes,leaves
        nodes+=1
        # The minimum per directed displacement bounds all descendants.
        if not ordinary:
            negative = {}
            for u,a,b,w in available:
                if w<0 and not a&no and not b&yes and w<negative.get(u,0):
                    negative[u] = w
            target = goal-sum(negative.values())
        else:
            target = goal
        first = -1
        cost = 0
        for i,q in enumerate(amounts):
            if q<demand:
                if first<0: first=i
            elif q>demand:
                cost += remap[i].get(masks[i],normal[i][q]) if q<=5 else normal[i][q]
                if cost>=target: return
        if first>=0:
            # Separate by the first new contributor at a deficient receiver.
            for b in possible[first]:
                if (yes|no)&b:continue
                change(b,1)
                branch(yes|b,no,ordinary,available)
                change(b,-1)
                no |= b
            return
        leaves+=1
        # Only disabling a positive or enabling a negative can make an
        # extension worse. Partition by the first newly added relevant bit.
        extra = 0
        if ordinary:
            rest=yes^1
            while rest:
                k=rest & -rest
                rest-=k
                entry=positives.get(k)
                if entry:
                    region,table=entry
                    w,b=table.get(yes&region,(0,0))
                    cost+=w
                    extra|=b
        else:
            for u,a,b,w in available:
                if a&no or b&yes: continue
                if a&yes==a:
                    cost+=w
                    if w>0: extra |= b
                elif w<0:
                    extra |= a
        if cost<goal:
            raise ValueError(('insufficient credit',cost,[p for p in large if bit[p]&yes]))
        extra &= ~(yes|no)
        while extra:
            k = extra & -extra
            extra -= k
            change(k,1)
            branch(yes|k,no,ordinary,available)
            change(k,-1)
            no |= k
    change(1,1)
    branch(1,0,True,[])
    print('Ignoring deductions',nodes,'nodes',leaves,'satisfied cases',flush=True)
    change(1,-1)
    for yes,no in anchors:
        allowed = [r for r in rules if not r[1]&no and not r[2]&yes]
        for b in updates:
            if yes&b:change(b,1)
        branch(yes,no,False,allowed)
        for b in updates:
            if yes&b:change(b,-1)
    print('Negative representatives',len(anchors),'total nodes',nodes,'satisfied cases',leaves)
    print('PASS each tower has adjusted excess at least',goal//240)

if __name__=='__main__':
    verify(json.loads(Path(sys.argv[1]).read_text()))
