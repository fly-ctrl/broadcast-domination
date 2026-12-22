"""Projection inequalities for all integer strengths >=64, plus small constructions.
Read the accompanying proof for the domain and reduction. No floating point.
"""
from itertools import product
from collections import Counter

S=32768             # one normalized strength
E=S//64             # maximum error in either coordinate
# A probe can prove one of three projection inequalities by ruling out
# all towers except its list, with every signed projection <= strength.
F={(0,0),(-1,0),(1,0),(0,1)}
G={(0,0),(0,1),(-1,0),(1,1)}
H={(0,0),(1,1),(0,1),(1,0)}
test=[(0,16),(-9,18),(6,24),(-14,0),(0,31),(16,0),(14,14),(14,-14),(0,8),
      (8,0),(4,24),(12,-24),(-12,8),(4,8),(12,16)]
test+=[(4*i,4*j) for i,j in product(range(-7,8),range(8))]
probes=[(i*S//32,j*S//32) for i,j in dict.fromkeys(test)]

def impossible(high,a):
    # a is a lower bound on normalized D.
    b=2*S-a
    return (4*a>5*S or 4*high<=4*a*a+b*b-2*b*E-148*E*E or
            64*high<=9*(2*S+a)**2-10*(2*S+a)*E-512*E*E)

def images(p,q,z,w,P,Q,Z,W):
    for i,j in product(range(-8,9),range(-3,4)):
        l=min(i*p,i*P)-max(j*z,j*Z)
        r=max(i*p,i*P)-min(j*z,j*Z)
        if l>=2*S or r<=-2*S:continue
        b=min(i*q,i*Q)+min(j*w,j*W)
        t=max(i*q,i*Q)+max(j*w,j*W)
        if b<2*S and t>-2*S:
            yield (i,j),l,r,b,t

def check(low,high):
    p,q,z,w=low
    P,Q,Z,W=high
    area=P*W+Q*Z
    a=S
    if impossible(area,a):return 'area'
    if 3*(p*w+q*z)>3*(5*S//4)**2+(3*S//4)**2+2*E**2:return 'mass'
    f=g=h=False
    def sufficient():
        C=2*S+a
        return ((h or P+Q+Z+W<=C) and
                (W<=a or (f or 2*P+W<=C) and (g or 2*(Q+W)<=C)))
    if sufficient():return 'direct'
    towers=list(images(*low,*high))
    for x,y in probes:
        dx=E if x else 0
        dy=E if y else 0
        possible=set()
        total=0
        for index,l,r,b,t in towers:
            d=max(0,l-x-dx,x-r-dx,b-y-dy,y-t-dy)
            if d<S:
                total+=S-d
                possible.add(index)
        a=max(a,2*S-total)
        if impossible(area,a):return 'insufficient signal'
        if x==0 and W-y+dy<=S and possible<=F:f=True
        if max(Q+y+dy,Q+W-y+dy)<=S and possible<=G:g=True
        if max(P-x+dx,Z+x+dx,Q+W-y+dy)<=S and possible<=H:h=True
        if sufficient():return 'fixed probes'
    # Use B/2 and (A+B)/2. Round y first, then x to match parity.
    for m,allowed in enumerate([G,H]):
        x,X=m*p-Z,m*P-z
        y,Y=m*q+w,m*Q+W
        if Y>2*S-2*E:continue
        if all(i in allowed or max(2*l-X-2*E,x-2*r-2*E,2*b-Y-E,y-2*t-E)>=2*S
               for i,l,r,b,t in towers):
            if m:h=True
            else:g=True
    if sufficient():return 'midpoints'
    return None

def large():
    todo=[([S//2,0,0,S//2],[S,S,S,4*S])]
    counts=Counter()
    while todo:
        lo,hi=todo.pop()
        lo[0]=max(lo[:3])
        hi[0]=min(hi[0],hi[3])
        hi[1]=min(hi[0],hi[1])
        hi[2]=min(hi[0],hi[2])
        lo[3]=max(lo[3],lo[0])
        if any(a>b for a,b in zip(lo,hi)):
            counts['ordering']+=1
            continue
        ok=check(lo,hi)
        if ok:
            counts[ok]+=1
            continue
        k=max(range(4),key=lambda j:hi[j]-lo[j])
        if hi[k]-lo[k]<2:raise ArithmeticError(('unresolved',lo,hi))
        mid=(hi[k]+lo[k])//2
        a,b=hi.copy(),lo.copy()
        a[k]=b[k]=mid
        todo.extend([(lo,a),(b,hi)])
        counts['split']+=1
    if sum(counts.values())!=1+2*counts['split']:raise ArithmeticError('subdivision')
    print('Real interval proof',dict(counts),'nodes',sum(counts.values()))

def construction():
    hits=0
    for C in range(1,48):
        M,e=divmod(C,2)
        n=M+2*e
        d=(3*n+8)//16
        p,q,z,w=M+e-2*d,M+e-4*d,2*d-e,4*d-e
        for t in range(3,C+1):
            r=4*t-C
            if not 2<=r<=t:continue
            a,b=2*t-r,r//2
            if 6*n*d-16*d*d-2*e*(M+1)<=a*a+b*b-(r+b)%2:continue
            if min(p,q,z,w)<0:raise ArithmeticError('shape')
            hits+=1
            # The rectangle contains the parallelogram with vertices 0,A,B,A+B.
            for x,y in product(range(-z,p+1),range(q+w+1)):
                val=sum(max(0,t-max(abs(x-i*p+j*z),abs(y-i*q-j*w)))
                        for i,j in product(range(-3,4),repeat=2))
                if val<r:raise ArithmeticError((t,r,x,y,val))
            print('Small second branch',t,r,(p,q,z,w),'determinant',p*w+q*z)
    print('Small direct constructions',hits)

if __name__=='__main__':
    construction()
    large()
    print('PASS large grid lattice bounds and small constructions')
