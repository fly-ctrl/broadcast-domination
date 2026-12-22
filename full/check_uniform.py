"""Independent finite checks for the uniform-signal theorem.
All transforms are tested by integer polynomial division at primitive roots.
No approximate angles, trigonometric identities or floating point.
"""
from functools import lru_cache
from math import gcd

def require(ok,v):
    if not ok: raise ArithmeticError(v)
def trim(p):
    while p and p[-1]==0:
        p.pop()
    return p

def divide(p,q):
    # input monic q, in increasing order
    p = trim(p[:])
    out = [0]*max(0,len(p)-len(q)+1)
    while len(p)>=len(q):
        m = len(p)-len(q)
        a = p[-1]
        out[m] = a
        for i,b in enumerate(q):
            p[i+m]-=a*b
        trim(p)
    return out,p

@lru_cache(None)
def cyclotomic(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            p,r = divide(p,cyclotomic(d))
            require(not r,(n,d))
    return p

def vanishes(t,n,a,b):
    f = [0]*n
    for x in range(1-t,t):
        for y in range(1-t+abs(x),t-abs(x)):
            f[(a*x+b*y)%n]+=t-abs(x)-abs(y)
    return not divide(f,cyclotomic(n))[1]

def roots():
    count = zeros = 0
    for n in range(2,41):
        for a in range(n//2+1):
            for b in range(a,n//2+1):
                for t in range(3,17):
                    z = vanishes(t,n,a,b)
                    predicted = 0<a<b and (2*t*a)%n==0 and (2*t*b)%n==0
                    require(z==predicted,(t,n,a,b,z))
                    count+=1
                    zeros+=z
    require(vanishes(2,3,1,1),'exception missed')
    require(not vanishes(7,94*119,27*119,57*94),'rounding control')
    print('Modes tested',count,'zeros',zeros,'two controls passed')

def construct():
    count = 0
    for t in range(3,31):
        n = 2*t
        K = [0]*n
        # Direct signal kernel on receiver residues, in grid coordinates.
        for i in range(1-t,t):
            for j in range(1-t,t):
                K[(i-2*j)%n]+=max(0,t-abs(i)-abs(j))
        for h in range(1,n+1):
            feasible = (h*(2*t*t+1))%6==0
            require(feasible==(h%gcd(n,6)==0),(n,h))
            vals = [sum(K[(k-i)%n] for i in range(h)) for k in range(n)]
            require((min(vals)==max(vals))==feasible,(n,h,vals))
            if feasible:
                require(6*min(vals)==h*(2*t*t+1),(n,h,vals))
            count+=1
    print('Direct constructions and rejected sizes',count)
if __name__=='__main__':
    roots()
    construct()
