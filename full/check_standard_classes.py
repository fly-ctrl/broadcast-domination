"""Test the congruences for standard representatives against the actual basis.
This complements the analytic count in Section 29. All arithmetic is integral.
"""
from itertools import product
from math import gcd

def standard(C):
    # Is a maximizing second-branch basis standard up to symmetry?
    M,e=divmod(C,2)
    possible=[]
    for d in range((M+e)//4+1):
        p,q=M+e-2*d,M+e-4*d
        z,w=2*d-e,4*d-e
        v=p*w+q*z
        primitive=min(gcd((p+q)//2,(w-z)//2),gcd((p-q)//2,(w+z)//2))==1
        possible.append((v,primitive))
    return max(possible)

def compare(f,t):
    C=3*t+f
    M,e=divmod(C,2)
    v,b=standard(C)
    J=(3*M+e+4)//8
    H3=J*(3*M+e-4*J)
    d=(3*(M+2*e)+8)//16
    s=abs(3*M-16*d)
    criterion=(not e and (s==1 or (s in (2,4) and d%2==1) or (s==3 and f%3!=0)))
    if criterion!=(H3<=v and b):raise ArithmeticError((f,t,C,s,d,v,b,H3))
    if f==0:
        k=t//2
        if v<=t*t+k*k-(k+t)%2:raise ArithmeticError(('first branch',t))
    return criterion
if __name__=='__main__':
    for f in range(64):
        remaining=[t%64 for t in range(128,192) if compare(f,t)]
        if len(remaining)!=(8 if f%3==0 else 12):raise ArithmeticError(f)
        if f==0:
            print('Diagonal classes not excluded',remaining)
            for t in range(17,512):
                if compare(f,t)!=(t%64 in remaining):raise ArithmeticError(t)
    print('PASS counts and direct projections on 64 offsets and the diagonal through 511')
