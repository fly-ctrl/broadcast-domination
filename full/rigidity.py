"""Equality analysis for the 3/17 certificate. Python 3 standard library."""
import collections
import itertools
import json
import runpy
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
lib = runpy.run_path(str(here / 'verify17.py'))
check, minus, dist = (lib[k] for k in ('check', 'minus', 'dist'))
origin = (0, 0)
B = sorted(lib['large'], key=lambda x: (dist(x), x))
A = lib['small']
bit = {x: 1 << i for i, x in enumerate(B)}

def enumerate_tight(data):
    unit, price, code, transfers = lib['prepare'](data)
    # At a receiver y, project EXACT valid one-unit patterns onto successive
    # prefixes in this search's ordering of B. Retain the largest possible
    # charge for the tower at zero. That tower is always present.
    receivers = []
    for y in A:
        u = minus(origin, y)
        candidates = [p for p in B if dist(p,y)<=2]
        slots = {p: code[minus(p,y)] for p in candidates}
        prefixes = [0]
        for p in candidates:
            prefixes.append(prefixes[-1] | bit[p])
        full = {}
        for t in range(1,1<<13,2):
            chosen = [p for i,p in enumerate(candidates) if t>>i & 1]
            if sum(3-dist(p,y) for p in chosen)<3:
                continue
            z = sum(slots[p] for p in chosen)
            if sum(price[minus(p,y)][z] for p in chosen)!=unit:
                continue
            full[sum(bit[p] for p in chosen)] = price[u][z]
        tables = {prefixes[13]:full}
        for j in range(12,0,-1):
            tab = {}
            for m,w in tables[prefixes[j+1]].items():
                key = m & prefixes[j]
                tab[key] = max(tab.get(key,-1),w)
            tables[prefixes[j]] = tab
        receivers.append((prefixes[-1],tables))
    rules = []
    for (u,ps),w in transfers.items():
        region = sum(bit[p] for p in B if dist(p,u)<=4)
        towers = sum(bit[p] for p in ps)
        rules.append((region,towers,w))
    # Each undecided rule is retained for each child on which it can
    # still apply. Fully determined transfers are added exactly once.
    stack = [(1,1,0,rules)]
    eq = set()
    while stack:
        k,occ,fixed,left = stack.pop()
        known = (1<<k)-1
        bound = fixed
        for region,tables in receivers:
            v = tables[known & region].get(occ & region)
            if v is None:
                break
            bound += v
        else:
            rem = []
            for area,towers,w in left:
                if (occ ^ towers) & (known & area):
                    continue
                if area<=known:
                    fixed += w
                    bound += w
                else:
                    bound += max(0,w)
                    rem.append((area,towers,w))
            if 3*bound < 17*unit:
                continue
            if k==len(B):
                check(not rem and 3*bound==17*unit,'unexpected overload')
                eq.add(frozenset(p for p in B if occ & bit[p]))
            else:
                stack.extend([(k+1,occ,fixed,rem),(k+1,occ|(1<<k),fixed,rem)])
    return eq

def translate(S,v):
    return frozenset((x+v[0],y+v[1]) for x,y in S)

def neighbor_lists(stars):
    # Index by the exact set on the overlap in the *original* coordinates.
    neighbors = collections.defaultdict(list)
    domains = {p:translate(B,p) for p in B}
    for pattern in stars:
        for w in pattern-{origin}:
            p = minus(origin,w)
            neighbors[p,translate(pattern,p).intersection(B)].append(pattern)
    return {S:{v:neighbors[v,S & domains[v]] for v in S-{origin}} for S in stars}

def tuples(S,lists):
    # Occupied and unoccupied sites must agree for EVERY pair.
    vs = list(lists)
    for row in itertools.product(*(lists[v] for v in vs)):
        P = {origin:S}
        P.update({v:translate(T,v) for v,T in zip(vs,row)})
        occupied = frozenset.union(*P.values())
        if all(occupied & translate(B,v)==T for v,T in P.items()):
            yield row

def phases():
    # Period-17 masks, in original coordinates. Includes all translations.
    out = set()
    cell = set(itertools.product(range(17),repeat=2))
    for g in lib['sym']:
        for k in range(17):
            out.add(frozenset((i,j) for i,j in cell
                              for x,y in [g((i,j))] if (x-4*y+k)%17 in {0,3,10}))
    return out

def prove(data):
    stars = enumerate_tight(data)
    if len(sys.argv)>1:
        out = sorted(sum(bit[p] for p in S) for S in stars)
        Path(sys.argv[1]).write_text(''.join(str(x)+'\n' for x in out))
    print('Locally tight stars',len(stars))
    for _ in range(3):
        stars = {S for S,L in neighbor_lists(stars).items() if all(L.values())}
        print('After pair test',len(stars))
    stars = {S for S,L in neighbor_lists(stars).items() if next(tuples(S,L),None) is not None}
    print('After simultaneous test',len(stars))
    models = phases()
    centered = [M for M in models if origin in M]
    known = {frozenset((x,y) for x,y in B if (x%17,y%17) in M) for M in centered}
    check(len(models)==68 and len(centered)==12 and known==stars and len(stars)==12,
          'model mismatch')
    for S,L in neighbor_lists(stars).items():
        check(len(list(tuples(S,L)))==1,'nonunique neighbor extension')
    # Propagation used in the quantitative stability estimate.
    for model in centered:
        reached = {origin}
        for _ in range(2):
            reached = {p for v in reached for p in translate(B,v)
                       if (p[0]%17,p[1]%17) in model}
        for q in lib['diamond'](3):
            check(any(dist(q,p)<=2 for p in reached), ('propagation',q))
    print('Two-step test passed for all centered models')
    print('PASS 68 global models, 12 distinct centered stars, unique neighboring tuples')

if __name__=='__main__':
    prove(json.loads((here / 'shares.json').read_text()))
