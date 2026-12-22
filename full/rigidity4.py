"""Classify optimal periodic strength-four broadcasts, demand three or four.
Supply the text output path from partition4.cpp as the argument.
"""
from itertools import product
from pathlib import Path
import sys

def need(ok,detail):
    if not ok: raise ArithmeticError(detail)
def norm(x):
    return abs(x[0])+abs(x[1])
def shift(q,u):
    return q[0]+u[0],q[1]+u[1]
def reflect(x):
    return (x[0],-x[1])

D = sorted(((x,y) for x,y in product(range(-6,7),repeat=2) if abs(x)+abs(y)<=6),
           key=lambda p:(norm(p),p))
O = (0,0)
C = frozenset(D)
def choices(stars):
    available = {}
    for S in stars:
        for x,y in S-{O}:
            v = (-x,-y)
            lens = C & {shift(p,v) for p in S}
            available.setdefault((v,lens),set()).add(S)
    domain = {v:{shift(p,v) for p in D} for v in D}
    return {S:{v:available.get((v,S & domain[v]),set()) for v in S-{O}}
            for S in stars}

def verify(demand,file):
    masks = [int(x) for x in Path(file).read_text().splitlines()]
    need(all(0<m<2**85 and m%2 for m in masks),'invalid input')
    stars = {frozenset(p for i,p in enumerate(D) if (m>>i)&1) for m in masks}
    need(demand in (3,4) and len(stars)=={3:17800,4:1932}[demand],'rerun partition4 on original certificate')
    for _ in range(2):
        stars = {S for S,L in choices(stars).items() if all(L.values())}
        print('After overlap test',len(stars))
    if demand==3:
        T = frozenset((x,y) for x,y in D if (x-8*y)%13==0)
        need(stars=={T,frozenset(map(reflect,T))},'unknown lattice')
        for S,L in choices(stars).items():
            need(all(opts=={S} for opts in L.values()),'orientation mismatch')
        print('PASS two lattice stars, orientation is forced')
        return
    T = frozenset((x,y) for x,y in D if (x-3*y)%10==0)
    family = {T:0, frozenset(map(reflect,T)):1}
    for a,b in product((0,1),repeat=2):
        bits = {-1:a,0:0,1:b}
        S = frozenset((x,y) for x,y in D if (x-y)%5==0 and x%2==bits[(x-y)//5])
        family[S] = 2
        family[frozenset(map(reflect,S))] = 3
    need(set(family)==stars and len(stars)==10,'unknown star')
    for S,L in choices(stars).items():
        for v,opts in L.items():
            need(opts and all(family[T]==family[S] for T in opts),(S,v))
    print('PASS two lattice stars and eight chain stars, family consistent')
    # Direct check on one strip, both parities, arbitrary adjacent choices.
    for a,b,x,k in product((0,1),(0,1),(0,1),range(5)):
        y = x-k
        s = 0
        for i,j in product(range(-3,4),repeat=2):
            u,v = x+i,y+j
            if (u-v==0 and u%2==a) or (u-v==5 and u%2==b):
                s+=max(0,4-abs(i)-abs(j))
        need(s>=4,(a,b,x,y,s))
    print('All 40 strip cases pass')
if __name__=='__main__':
    verify(int(sys.argv[1]),sys.argv[2])
