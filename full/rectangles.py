"""Exact checks of all local regions and residue classes for finite (3,3) grids."""
from pathlib import Path
from itertools import product
import json
import sys

base = {0,3,10}
def need(z,msg):
    if not z:raise ValueError(msg)
def inside(mask,h):
    return (mask>>(h%17))&1
def supply(occ,i,j):
    return sum((3-abs(x)-abs(y))*occ(i+x,j+y)
               for x in range(-2,3) for y in range(-2,3) if abs(x)+abs(y)<3)

class Pattern:
    def __init__(self,rims,tables):
        self.edge=dict(zip((-4,4,1,-1),rims))
        self.tab={}
        self.change={}
        for a,b in product((1,-1),(-4,4)):
            k=','.join(map(str,(a,b,self.edge[b],self.edge[a])))
            A=tables[k]
            need(len(A)==17 and all(0<=M<2**36 for M in A),k)
            self.tab[a,b]=A
            for s,M in enumerate(A):
                prior=sum(self.nominal(i,j,a,b,s) for i in range(6) for j in range(6))
                self.change[a,b,s]=bin(M).count('1')-prior
    def nominal(self,i,j,a,b,s):
        r=(a*i+b*j+s)%17
        return int(r in base)+(j==0)*inside(self.edge[b],r)+(i==0)*inside(self.edge[a],r)
    def local(self,i,j,a,b,s):
        if min(i,j)<0:return 0
        if max(i,j)<6:return (self.tab[a,b][s]>>(6*i+j))&1
        return self.nominal(i,j,a,b,s)
    def inspect(self):
        # A half-plane check in both tangential directions as specified by a,b.
        for c,M in self.edge.items():
            need(all(not inside(M,r) for r in base) and sum(inside(M,i) for i in range(17))==3,c)
            tangent=1 if abs(c)==4 else -4
            def occ(i,j):
                if j<0:return 0
                r=(i*tangent+j*c)%17
                return int(r in base)+(j==0)*inside(M,r)
            for x in range(17):
                for y in range(2):
                    need(supply(occ,x,y)>=3,('side',c,x,y))
        for a,b,s in self.change:
            for i,j in product(range(8),repeat=2):
                w=supply(lambda x,y:self.local(x,y,a,b,s),i,j)
                need(w>=3,('corner',a,b,s,i,j))
        print('Corner changes summed over phases',
              [sum(self.change[a,b,s] for s in range(17)) for b in (-4,4) for a in (1,-1)])
    def count(self,m,n,s):
        # Width m in x, height n in y. Count each of the three bulk
        # residues per row, then both horizontal and vertical sides.
        def occurrences(length,step,start,res):
            first=((res-start)*pow(step,-1,17))%17
            return (length+16-first)//17
        total=sum(occurrences(m,1,s-4*y,r) for y in range(n) for r in base)
        for a,x in ((1,0),(-1,m-1)):
            total+=sum(occurrences(n,-4,s+x,r)for r in range(17)if inside(self.edge[a],r))
        for b,y in ((-4,0),(4,n-1)):
            total+=sum(occurrences(m,1,s-4*y,r) for r in range(17)if inside(self.edge[b],r))
            for a,x in ((1,0),(-1,m-1)):
                total+=self.change[a,b,(x-4*y+s)%17]
        return total
    def materialize(self,m,n,s):
        def tower(x,y):
            a,x0=(1,0) if x<m//2 else (-1,m-1)
            b,y0=(-4,0) if y<n//2 else (4,n-1)
            return self.local(abs(x-x0),abs(y-y0),a,b,(s+x0-4*y0)%17)
        T={(x,y) for x in range(m) for y in range(n) if tower(x,y)}
        need(all(supply(lambda i,j:int((i,j) in T),x,y)>=3 for x in range(m) for y in range(n)),(m,n,s))
        need(len(T)==self.count(m,n,s),('count',m,n,s))
        return [''.join('#' if (x,y) in T else '.' for x in range(m)) for y in range(n)]

def load():
    data=json.loads(Path(__file__).with_name('corners.json').read_text())
    need(data['size']==6,'invalid size')
    return [Pattern(X,data['corner']) for X in data['sets']]
def best(m,n,P):
    return min((p.count(m,n,s),i,s) for i,p in enumerate(P) for s in range(17))
def verify(P):
    for s in range(17):
        need(supply(lambda x,y:int((x-4*y)%17 in base),s,0)>=3,s)
    for p in P:p.inspect()
    worst=-10**6
    for m,n in product(range(16,33),repeat=2):
        w,i,s=best(m,n,P)
        excess=17*w-(3*m*n+6*m+6*n)
        need(excess<=-34,(m,n,w))
        worst=max(worst,excess)
        P[i].materialize(m,n,s)
    print('PASS all 289 size pairs, largest numerator correction',worst)
if __name__=='__main__':
    P=load()
    if len(sys.argv)==1:verify(P)
    else:
        m,n=map(int,sys.argv[1:])
        need(min(m,n)>=16,'side below 16')
        w,i,s=best(m,n,P)
        print(w,'towers. Width',m,'height',n,'set',i,'phase',s)
        print(*P[i].materialize(m,n,s),sep='\n')
