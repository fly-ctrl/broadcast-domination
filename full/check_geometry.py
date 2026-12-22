"""Exact arithmetic aids for the geometric proof. No optimization library.
Monomials in d=D-80r and z=r-2 (grid) or z=r (plane) are nonnegative.
This audits the constant choices, not the proof's geometric implications.
"""
from fractions import Fraction as Q
from itertools import product

def check(b,x):
    if not b: raise ArithmeticError(x)

class Poly(dict):
    def __add__(self,p):
        a = Poly(self)
        for k,v in aspoly(p).items():
            a[k] = a.get(k,0)+v
        return a
    __radd__ = __add__
    def __mul__(self,p):
        a = Poly()
        for (i,j),v in self.items():
            for (x,y),w in aspoly(p).items():
                a[i+x,j+y] = a.get((i+x,j+y),0)+v*w
        return a
    __rmul__ = __mul__
    def __neg__(self):
        return self*(-1)
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return x+(-self)
    def __truediv__(self,c):
        return self*Q(1,c)
def aspoly(x):
    return x if isinstance(x,Poly) else Poly({(0,0):Q(x)})

def arithmetic(grid):
    d = Poly({(1,0):Q(1)})
    r = Poly({(0,1):Q(1)}) + 2*grid
    D = d+80*r
    R,h = D/2,r/2
    W = R+14*r
    guard = 5*D*r
    # All expressions below have strictly positive slack, including
    # d=0 and (on the grid) r=2. In the plane z=r is strictly positive.
    tests = {
        'band separation': (D-W)*16*r-guard,
        'no fourth interval': 3*(D-16*r)-(2*W+D+r),
        'no nonadjacent intersection': 2*(D-16*r)-(D+r),
        'one quadrant': D-16*r-W,
        'double transverse miss': (D-h)*Q(51,10)*r-guard,
        'test ray available': 13*r-grid-2*Q(61,10)*r,
        'minimum test fits': W-(R+h+h+2*grid),
        'adjacent separation': (D-R-r)*11*r-guard,
        'group uniqueness': D-16*r-26*r,
        'corner remains in quadrant': R-12*r,
        'seam test fits horizontally': W-(R+h+12*r),
        'overlap pays for bad windows': (guard-grid)/2 -
            (h*(D+r+2*grid)+2*h*(2*W+2*17*r+6*grid)),
        'overlap pays for parity': (D-13*r-grid)/2 - 8*r,
        'no second neighbor': D-2*r,
    }
    for key,p in tests.items():
        check(all(v>=0 for v in p.values()),(key,p))
        check(any(i==0 and (j==0 or not grid) and v>0 for (i,j),v in p.items()),(key,p))
    print('grid' if grid else 'plane',len(tests),'strict polynomial inequalities')

def seam_orientation():
    # Reconstruct the four centers using the inward endpoints of
    # their aligned horizontal and vertical seams, not the lattice basis.
    count = 0
    for side in (0,1):
        for D,w,z in product((80,81),(1,2,3,4),(1,2,3,4)):
            R = Q(D,2)
            centers = {}
            for x,y in product((-1,1),repeat=2):
                i,j = ((1+y)//2,(1-x)//2) if side==0 else ((1-y)//2,(1+x)//2)
                centers[x,y] = (x*R+i*w,y*R+j*z)
            for y in (-1,1):
                e = tuple(a-b for a,b in zip(centers[1,y],centers[-1,y]))
                n = tuple(a-b for a,b in zip(centers[y,1],centers[y,-1]))
                check(e==(D,(2*side-1)*z) and n==((1-2*side)*w,D),(side,e,n))
                count += 1
    print('aligned neighbor identities',count)

def integer_cases():
    trials = 0
    for r in range(2,161):
        D = 80*r + r%2
        h,R = Q(r,2),Q(D,2)
        t = int(R+h)
        a = range(int(R)+1,t+1)
        b = range((D+1)//2,t+1)
        total = sum(Q(2*(t-k),r) for k in a)+sum(Q(2*(t-k),r) for k in b)
        check(total<=h,('boundary weights',r,total))
        for u in range(1,r):
            v = r-u
            f = (r//2)**2 - ((r-r//2)%2)
            check(u*v+1<=f-D%2+2*r,('surcharge',r,u,v))
            trials+=1
    print('integer side sums and sample surcharges',trials)
if __name__=='__main__':
    arithmetic(0)
    arithmetic(1)
    seam_orientation()
    integer_cases()
