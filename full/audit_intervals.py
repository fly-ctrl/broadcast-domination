"""Projection audit (Section 27). Closed boxes, integer arithmetic only.

Use three probes that depend on the basis. Bound the difference between
each probe and a center as ONE linear form in the unknowns before rounding.
Also use fixed probes on a coarse mesh.
"""
from collections import Counter
from itertools import product

S = 65536
E = S//64
I = [(i,j) for j in range(-3,4) for i in range(-8,9)]
F = {(0,0), (1,0), (-1,0), (0,1)}
G = {(0,0), (-1,0), (0,1), (1,1)}
H = {(0,0), (1,0), (0,1), (1,1)}

def near_zero(a,b,p,P,q,Q):
    # Minimum absolute value on the interval a[p,P]+b[q,Q].
    return max(0,min(a*p,a*P)+min(b*q,b*Q),-max(a*p,a*P)-max(b*q,b*Q))

def decide(low,high):
    p,q,z,w = low
    P,Q,Z,W = high
    cap = P*W+Q*Z
    if 3*(p*w+q*z)>3*(5*S//4)**2+(3*S//4)**2+2*E*E:
        return 'mass'
    def weak(a):
        if a>5*S//4:
            return True
        # Evaluate the two lower bounds at D=a, with t*lambda^2 <= S*E.
        b = 2*S-a
        return (4*cap<=4*a*a+b*b-2*b*E-4*E*E-9*S*E//4 or
                64*cap<=9*(2*S+a)**2-10*(2*S+a)*E-256*E*E-4*S*E)
    if weak(S):
        return 'determinant'
    active=[]
    for i,j in I:
        l=min(i*p,i*P)-max(j*z,j*Z)
        u=max(i*p,i*P)-min(j*z,j*Z)
        b=min(i*q,i*Q)+min(j*w,j*W)
        a=max(i*q,i*Q)+max(j*w,j*W)
        if l<2*S and u>-2*S and b<2*S and a>-2*S:
            active.append((i,j,l,u,b,a))
    def only(lst,a,b,c,d,X,Y):
        # Probe ((a*p-b*z)/2,(c*q+d*w)/2), with errors at most
        # X/2,Y/2. A supplier not on the list must be impossible.
        for i,j,*_ in active:
            if (i,j) in lst:
                continue
            if (near_zero(2*i-a,b-2*j,p,P,z,Z)<2*S+X and
                    near_zero(2*i-c,2*j-d,q,Q,w,W)<2*S+Y):
                return False
        return True
    f = W<=2*S-2*E and only(F,0,0,0,1,0,2*E)
    g = W<=2*S-2*E and only(G,0,1,0,1,2*E,E)
    h = Q+W<=2*S-2*E and only(H,1,1,1,1,2*E,E)
    def done(a):
        return ((h or P+Q+Z+W<=2*S+a)
                and (W<=a or (f or 2*P+W<=2*S+a) and (g or 2*(Q+W)<=2*S+a)))
    if done(S):
        return 'projections'
    lower=S
    for x,y in tests:
        dx = E if x else 0
        dy = E if y else 0
        total = 0
        possible=set()
        for i,j,l,u,b,a in active:
            far = max(0,l-x-dx,x-u-dx,b-y-dy,y-a-dy)
            if far<S:
                total += S-far
                possible.add((i,j))
        lower=max(lower,2*S-total)
        if weak(lower):
            return 'deficient'
        # Distinct successful probes may certify distinct inequalities.
        if x==0 and possible<=F and W-y+dy<=S:
            f=True
        if possible<=G and Q+y+dy<=S and Q+W-y+dy<=S:
            g=True
        if possible<=H and P-x+dx<=S and Z+x+dx<=S and Q+W-y+dy<=S:
            h=True
        if done(lower):
            return 'mesh'
    return None

tests=[(x*S//8,y*S//8) for x,y in [(0,4),(4,0),(-2,4),(1,6),(0,7),(3,3),(3,-3)]+
       list(product(range(-7,8),range(8)))]

def prove():
    root=([S//2,0,0,S//2],[S,S,S,4*S])
    stack=[root]
    stats=Counter()
    while stack:
        lo,hi=stack.pop()
        lo[0]=max(lo[0],lo[1],lo[2])
        lo[3]=max(lo[3],lo[0])
        hi[0]=min(hi[0],hi[3])
        hi[1]=min(hi[1],hi[0])
        hi[2]=min(hi[2],hi[0])
        if any(a>b for a,b in zip(lo,hi)):
            stats['empty']+=1
            continue
        result=decide(lo,hi)
        if result:
            stats[result]+=1
            continue
        width,i=max((b-a,j) for j,(a,b) in enumerate(zip(lo,hi)))
        if width<2 or stats['split']>=150000:
            raise ValueError((stats,lo,hi))
        lt,gt=hi.copy(),lo.copy()
        lt[i]=gt[i]=(hi[i]+lo[i])//2
        stack.extend([(gt,hi),(lo,lt)])
        stats['split']+=1
    if sum(stats.values())!=2*stats['split']+1:
        raise ArithmeticError('partition')
    print('PASS',sum(stats.values()),'closed boxes',dict(stats))
if __name__=='__main__':
    prove()

