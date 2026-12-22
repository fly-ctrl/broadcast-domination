"""Inverse strength on T(d,e) by exact quasi-polynomial evaluation.
Usage: python3 -I -B periodic.py d e r
The integer result requires no Fourier or optimization library.
"""
import sys

def mass(t):
    return (2*t**3+t)//3

def blocks(d,e):
    """Values for the d classes at strengths 0 through 2d-1.
    Add each distance shell once, then integrate the counts.
    """
    if d<=0:
        raise ValueError("d must be positive")
    counts = [0]*d
    values = [[0]*d]
    for n in range(2*d-1):
        for x in range(-n,n+1):
            y = n-abs(x)
            counts[(x-e*y)%d]+=1
            if y:
                counts[(x+e*y)%d]+=1
        values.append([v+c for v,c in zip(values[-1],counts)])
    return values

class Standard:
    def __init__(self,d,e):
        self.d = d
        self.tab = [[d*v-mass(t) for v in row]
                    for t,row in enumerate(blocks(d,e))]
    def signal(self,t):
        if t<0:
            raise ValueError('negative strength')
        d = self.d
        k,h = divmod(t,d)
        m = mass(t)
        return [(m+a+k*(b-a))//d for a,b in zip(self.tab[h],self.tab[h+d])]
    def minimum(self,r):
        if r<=0:
            raise ValueError("r must be positive")
        lo,hi = 0,1
        while min(self.signal(hi))<r:
            lo,hi = hi,2*hi
        while lo+1<hi:
            mid = (lo+hi)//2
            if min(self.signal(mid))>=r:
                hi = mid
            else:
                lo = mid
        return hi

if __name__=='__main__':
    if len(sys.argv)!=4:
        sys.exit('usage: python3 periodic.py d e r')
    d,e,r = map(int,sys.argv[1:])
    p = Standard(d,e)
    t = p.minimum(r)
    print('strength',t,'previous minimum',min(p.signal(t-1)),
          'new minimum',min(p.signal(t)))
