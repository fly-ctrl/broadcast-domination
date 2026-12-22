"""Compare polynomial coefficients in selected derivations. No sampling.
The equalities check the algebra only. The inequalities and domain restrictions
that permit their use are proved in the paper.
"""
from fractions import Fraction as Q
from itertools import product

# A monomial is a sorted tuple of variable names, with repetitions.
class Polynomial(dict):
    def __add__(self, other):
        a = self.copy()
        for u,c in poly(other).items():
            a[u] = a.get(u,0)+c
        return Polynomial({u:c for u,c in a.items() if c})
    __radd__ = __add__

    def __mul__(self, other):
        result = Polynomial()
        for u,c in self.items():
            for v,d in poly(other).items():
                w=tuple(sorted(u+v))
                result[w]=result.get(w,0)+c*d
        return result+0
    __rmul__ = __mul__

    def __neg__(self):
        return self*(-1)
    def __sub__(self, other):
        return self+(-other)
    def __rsub__(self, other):
        return -self+other
    def __truediv__(self, n):
        return self*Q(1,n)
    def __pow__(self, n):
        if n!=2:
            raise ValueError(n)
        return self*self

def poly(x):
    if isinstance(x, Polynomial):
        return x
    if not isinstance(x,(int,Q)):
        raise TypeError(x)
    return Polynomial({():Q(x)}) if x else Polynomial()

def symbols(s):
    return [Polynomial({(v,):Q(1)}) for v in s.split()]

checks=0
def same(lhs,rhs):
    global checks
    diff=poly(lhs)-poly(rhs)
    if diff:
        raise ArithmeticError(dict(diff))
    checks+=1

def plane():
    t,r,p,w,x=symbols('t r p w x')
    # Sections 20 to 23. Difference of the two determinants.
    same(64*((2*t-r)**2+r**2/4)-9*(4*t-r)**2,112*t**2-184*t*r+71*r**2)
    a=2-r
    C=2+a
    same(3*(a**2+r**2/3-2*(a-r/3)),4*(a-1)*(a-2))
    same((2*p-1)*(C-2*p)+2*(1-p), 1+a**2/4-4*(p-C/4)**2)
    same(a**2+r**2/4-1-a**2/4,a*(a-1))
    same(p*(C-2*p)+(3*p-a)**2/16,
         ((16*C-6*a)**2/92+a**2-23*(p-(16*C-6*a)/46)**2)/16)
    same(((16-6*x)**2/92+x**2)/16-Q(29,207),
         (x-Q(1,3))*(8*x-Q(28,3))/92)
    q=C/2-w
    p=(C-w)/2
    same(p*(w-q)+q*(C-w-q),9*C**2/64-(w-3*C/8)**2)

def diagonal():
    # Section 24. k stands for an arbitrary integer of the indicated parity.
    l,d=symbols('l d')
    for e,b in product((0,1),repeat=2):
        k=2*l+b
        t=2*k+e
        corr=k**2-(b+e)%2
        same((5*k-4*d)*(k+d+e)-t**2-corr,
             d*(k-4*d-4*e)+k*e-e+(b+e)%2)

def discrete():
    M,j,k,V,R,J,i,d,l=symbols('M j k V R J i d l')
    for e in (0,1):
        N=M+2*e
        C=2*M+e
        # The grid basis and the loss due to rounding, Section 25.
        p,q,z,w=M+e-2*d,M+e-4*d,2*d-e,4*d-e
        H2=6*N*d-16*d**2-2*e*(M+1)
        same(p*w+q*z,H2)
        same(H2,9*C**2/64-5*C*e/32+Q(17*e,64)-16*(d-3*N/16)**2)
        same(p,5*C/16-Q(e,16)-2*(d-3*N/16))
        # Section 28. R is the exact slack in the even sum bound.
        q=M+e-4*j-k
        p=q+2*j
        w=M-q-V
        z=2*M-p-q-w-R
        same(C-2*p-w,k+V)
        base=16*(j-3*N/16)**2
        same(9*N**2/16-2*e*(M+1)-(p*w+q*z),
             base+2*k**2-2*k*(N-6*j)+2*j*V+q*R)
        same(base+2*k**2-2*k*(N-6*j),
             16*(j-(3*N-6*k)/16)**2+k*(N-k)/4)
        same(base+2*l**2+2*l*(N-6*j)+2*j*l,
             16*(j-(3*N+5*l)/16)**2+l*N/8+7*l**2/16)
        same(base+2*j,16*(j-(3*N-1)/16)**2+3*N/8-Q(1,16))
        same(base+2*(N-e-4*j),16*(j-(3*N+4)/16)**2+N/2-1-2*e)
        # Section 29. The two cosets have period area J(3M+e-4J).
        H3=J*(3*M+e-4*J)
        same(H3,(3*C-e)**2/64-4*(J-(3*M+e)/8)**2)
        same(H3-H2,e*(C/16-Q(1,4))+16*(d-3*N/16)**2-4*(J-(3*M+e)/8)**2)
    # Section 31. Compare the k=-1 boundary with the third construction.
    H=(M+1-2*i)*(4*i-2)+(M+1-4*i)*2*i
    same(9*M**2/16-H,16*(i-(3*M+5)/16)**2+(2*M+7)/16)
    same(9*M**2/16-H,16*(i-3*M/16)**2+2+2*(M-6*i)+2*i)

if __name__=='__main__':
    plane()
    diagonal()
    discrete()
    print('PASS',checks,'exact polynomial identities, including both parity branches')

