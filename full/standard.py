"""Construct an optimal standard pattern x - e*y == 0 (mod d).
For integers t>=3, 2<=r<=t. Without arguments run a finite replication test.
"""
from math import gcd
import sys

def closest(a,b,m=1):
    """A nearest integer to a/b restricted to integers coprime to m."""
    lo=a//b
    hi=lo+1
    while gcd(lo,m)!=1:lo-=1
    while gcd(hi,m)!=1:hi+=1
    return min((lo,hi),key=lambda x:abs(b*x-a))

def pattern(t,r):
    if not 2<=r<=t or t<3:raise ValueError('need t >= 3 and 2 <= r <= t')
    D,m=2*t-r,r//2
    M,e=divmod(4*t-r,2)
    N=M+2*e
    b=D-2*closest(D-m,2,m)
    a=2*m-b
    if r==12 and t%6==0:
        b=4 if gcd((D-4)//2,5)==1 else 6
        a=10-b
    shapes=[(D,b,a,D)]
    j=closest(3*N,16,1 if e else M)
    shapes.append((M+e-2*j,M+e-4*j,2*j-e,4*j-e))
    if not e:
        i=closest(3*M+5,16)
        shapes.append((M+1-2*i,M+1-4*i,2*i,4*i-2))
    if t==8 and r==8:shapes.append((7,3,5,9))
    p,q,z,w=max(shapes,key=lambda h:h[0]*h[3]+h[1]*h[2])
    # Invert the change of coordinates and make the y projection primitive.
    x,y=(p+q)//2,(p-q)//2
    u,v=(w-z)//2,-((w+z)//2)
    d=abs(x*v-y*u)
    if 2*d!=p*w+q*z:raise ArithmeticError('index')
    if gcd(y,v)!=1:x,y,u,v=y,x,v,u
    # Apply the Euclidean algorithm to entire columns.
    while v:
        k=y//v
        x,y,u,v=u,v,x-k*u,y-k*v
    if abs(y)!=1 or abs(u)!=d:raise ArithmeticError('not standard')
    return d,(x*y)%d

def test():
    k=0
    for t in range(3,64):
        for r in range(2,t+1):
            d,e=pattern(t,r)
            received=[0]*d
            for x in range(1-t,t):
                l=t-abs(x)
                for y in range(1-l,l):
                    received[(x-e*y)%d]+=l-abs(y)
            if min(received)<r:raise ArithmeticError((t,r,d,e,min(received)))
            k+=1
    print('PASS standard constructions,',k,'pairs through t = 63')
    print('Diagonal indices',[pattern(t,t)[0] for t in range(3,16)])

if __name__=='__main__':
    if len(sys.argv)==1:test()
    elif len(sys.argv)==3:
        print('Optimal standard pattern (d,e)',pattern(*map(int,sys.argv[1:])))
    else:sys.exit('usage: python3 standard.py [t r]')
