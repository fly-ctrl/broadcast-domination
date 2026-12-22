"""Direct tests for the line-count theorem and inverse strength."""
from math import gcd
from pathlib import Path
from itertools import product,permutations
import runpy

api = runpy.run_path(str(Path(__file__).with_name('periodic.py')))
def require(b,o):
    if not b: raise ArithmeticError(o)

def direct(d,e,t):
    # Enumerate all offsets in a square. Only the central coset has towers.
    s = [0]*d
    for i in range(-t,t+1):
        for j in range(-t,t+1):
            s[(e*j-i)%d] += max(0,t-abs(i)-abs(j))
    return s

def standards():
    n = 0
    for d in range(1,21):
        for e in range(d):
            prog = api['Standard'](d,e)
            both = gcd(e*(e+1)*(e-1),d)==1
            for t in (0,1,2,3,4,5,2*d+1,3*d,4*d+3,5*d):
                s = direct(d,e,t)
                require(prog.signal(t)==s,(d,e,t))
                if t>=3:
                    if len(set(s))==1: require(both,(d,e,t))
                    if both and t%d==0: require(len(set(s))==1,(d,e,t))
                r = min(s)+1
                k = prog.minimum(r)
                require(k>t and min(direct(d,e,k-1))<r<=min(direct(d,e,k)),(d,e,t,r,k))
                n+=1
    p = api['Standard'](3,1)
    require(p.signal(2)==[2]*3,'small-strength exception')
    print(n,'standard profiles and inverse thresholds, including the order-three exception')

def lines():
    # All binary 3 by 3 tori, and permutation patterns through side 7.
    n = 0
    balanced = 0
    for d in range(3,8):
        cell = list(product(range(d),repeat=2))
        def patterns():
            if d==3:
                for i in range(1<<9):
                    yield {p for j,p in enumerate(cell) if i>>j&1}
            else:
                for perm in permutations(range(d)):
                    yield set(enumerate(perm))
        maps = []
        for t in (3,4,5,d,2*d):
            w = {p:0 for p in cell}
            for i,j in product(range(-t,t+1),repeat=2):
                w[i%d,j%d]+=max(t-abs(i)-abs(j),0)
            maps.append((t,{p:{q:w[(p[0]-q[0])%d,(p[1]-q[1])%d] for q in cell}
                            for p in cell}))
        for T in patterns():
            ok = all(len({sum((a*x+b*y)%d==k for x,y in T) for k in range(d)})==1
                     for a,b in [(1,0),(0,1),(1,1),(1,-1)])
            n+=1
            balanced+=ok
            for t,cost in maps:
                flat = len({sum(row[q] for q in T) for row in cost.values()})==1
                require(not flat or ok,(T,t))
                require(not ok or t%d or flat,(T,t))
    print(n,'binary patterns;',balanced,'balanced')
if __name__=='__main__':
    standards()
    lines()
