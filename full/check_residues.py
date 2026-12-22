"""Small integer checks for the residue-class comparisons and the lattice formulas."""

def bounds(t,r):
    D=2*t-r
    C=4*t-r
    M,e=divmod(C,2)
    m=r//2
    Ha=D*D+m*m-((m+e)%2)
    N=M+2*e
    d=(3*N+8)//16
    J=(3*M+e+4)//8
    p=M+e-2*d
    q=M+e-4*d
    z=2*d-e
    w=4*d-e
    Hb=p*w+q*z
    L=3*M+e-4*J
    return Ha,Hb,L*J

def strict(C):
    return C%2==1 or 10<=(3*C)%32<=22

def diagonal(t):
    k,b=divmod(t,2)
    d=1 if t==6 else (k+4-4*b)//8
    return (5*k-4*d)*(k+d+b)

def test():
    for f in range(32):
        classes=[j for j in range(32) if strict(3*j+f)]
        if len(classes)!=23:raise ArithmeticError((f,classes))
        if f==0:print('Diagonal residues',classes)
    for t in range(3,301):
        for r in range(2,t+1):
            C=4*t-r
            a,b,c=bounds(t,r)
            if C>20 and (c>b)!=strict(C):raise ArithmeticError((t,r,a,b,c))
            if t==r and t>=4 and t!=6:
                if c!=diagonal(t) or (c>max(a,b))!=strict(C):
                    raise ArithmeticError((t,a,b,c))
    print('PASS residue counts and comparisons through 300')

if __name__=='__main__':test()
