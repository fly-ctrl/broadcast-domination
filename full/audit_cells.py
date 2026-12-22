"""Construction audit, Sections 20, 24, 25, 29 and 31.

Use *all* support lines. Reconstruct affine forms by finite differences,
then enumerate independent triples of planes, including the box faces.
All computations (also the homogeneous coordinates) use integers.
"""
from itertools import product, combinations
from math import gcd
from functools import reduce

def check(b, detail):
    if not b:
        raise ArithmeticError(detail)

def grid(t, r, R, towers):
    check(len(towers)==len(set(towers)), 'coincident centers')
    def cuts(k):
        return {-R,R}|{q[k]+s for q in towers for s in (-t,t) if abs(q[k]+s)<=R}
    tested=0
    for x,y in product(cuts(0),cuts(1)):
        value=sum(max(t-max(abs(x-a),abs(y-b)),0) for a,b in towers)
        check(value>=r,('signal',x,y,t,r,value))
        tested+=1
    return tested

def plane():
    # A centered cell for (10,4), (-6,12) is inside this fixed square.
    P = [(10*i-6*j,4*i+12*j) for i,j in product(range(-3,4),repeat=2)]
    print('E endpoint vertices',sum(grid(t,4*t-32,8,P) for t in [10,11]))

def diagonal():
    def geom(t):
        k,e = divmod(t,2)
        d = (k+4-4*e)//8 if t!=6 else 1
        A = 5*k-4*d
        return t,A,3*k+e,k-2*d-e,4*k-2*d,3*k-2*d-k%2
    def centers(g):
        t,a,b,c,f,h=g
        check(max(abs(b),abs(c))<=a,g)
        return {(i,j,u):(i*a+j*b+u*f,i*a+j*c+u*h)
                for i,j,u in product(range(-5,6),range(-5,6),range(2))}
    slope=geom(16)
    check(slope==(16,36,24,6,30,22),slope)
    visits=0
    for s in range(4,24):
        ids=sorted({u for g in (geom(s),slope) for u,p in centers(g).items()
                    if max(map(abs,p))<=g[0]+g[1]})
        def points(g):
            d=centers(g)
            return [d[k] for k in ids]
        def positions(g,axis):
            return [-g[1],g[1]]+[p[axis]+v for p in points(g) for v in (-g[0],g[0])]
        for g in ([geom(s)] if s<8 else [geom(s+16*i) for i in range(4)]+[slope]):
            visits+=grid(g[0],g[0],g[1],points(g))
        if s>=8:
            start=geom(s+48)
            check(start==tuple(a+3*b for a,b in zip(geom(s),slope)),s)
            for axis in (0,1):
                pairs=list(zip(positions(start,axis),positions(slope,axis)))
                check(all((a-b)*(u-v)>=0 for (a,u),(b,v) in combinations(pairs,2)),
                      ('inversion',s,axis))
    print('F all pairwise order comparisons and',visits,'support vertices')

def cross(v,w):
    a,b,c=v[:3]
    x,y,z=w[:3]
    return b*z-c*y,c*x-a*z,a*y-b*x
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def primitive(p):
    g=reduce(gcd,p)
    if next(u for u in p if u)<0:
        g=-g
    return tuple(u//g for u in p)

def vertices(box, evaluate):
    # A list with fixed labels, with no filtering outside the receiver box.
    def positions(x,y,z):
        R,pts=evaluate(x,y,z,1)
        return [[-R,R]+[p[k]+s for p in pts for s in (-z,z)] for k in (0,1)]
    base=positions(0,0,0)
    e=[tuple(int(i==j) for j in range(3)) for i in range(3)]
    planes={u+(-b,) for u,ends in zip(e,box) for b in ends}
    samples=[positions(*u) for u in e]
    for k in (0,1):
        lines=[]
        for i,v in enumerate(base[k]):
            lines.append(tuple(sample[k][i]-v for sample in samples)+(v,))
        for p,q in combinations(lines,2):
            a,b,c,d=[u-v for u,v in zip(p,q)]
            values=[a*x+b*y+c*z+d for x,y,z in product(*box)]
            if min(values)<0<max(values):
                planes.add(primitive((a,b,c,d)))
    answers=set()
    for p,q,r in combinations(planes,3):
        v=cross(q,r)
        d=dot(p,v)
        if not d:
            continue
        n=tuple(-p[3]*i-q[3]*j-r[3]*k for i,j,k in zip(v,cross(r,p),cross(p,q)))
        if d<0:
            d=-d
            n=tuple(-i for i in n)
        if all(lo*d<=a<=hi*d for a,(lo,hi) in zip(n,box)):
            answers.add(primitive((*n,d)))
    check(all((*u,1) in answers for u in product(*box)),box)
    return len(planes),answers

def family(label, bits=(0,0)):
    # C=1920 to make the box endpoints integral. Fourth coordinate is
    # denominator, so positions and signals are scaled by it.
    def evaluate(x,y,t,d):
        M=960*d
        if label=='H':
            e,b=bits
            J,g=x,y
            A=M-2*J,M-J
            B=2*J-2*e*g,-J-2*e*g
            shift=-e*g,(2*b-e)*g
            R=480*d+e*g
        else:
            p,h=x,y
            A=p,2*p-M-h
            B=p-M+(h if label=='G' else -h),2*M-2*p
            shift=0,0
            R=480*d+(0 if label=='G' else h)
        pts=[]
        for i,j in product(range(-2,3),repeat=2):
            sign=2*((i+j)%2)-1
            pts.append(tuple(i*a+j*b+sign*c for a,b,c in zip(A,B,shift)))
        return R,pts
    box={'G':[(540,660),(0,30)],'H':[(348,372),(0,5)],'I':[(584,616),(0,10)]}[label]+[(624,640)]
    n,V=vertices(box,evaluate)
    count=0
    for x,y,t,d in V:
        R,pts=evaluate(x,y,t,d)
        count+=grid(t,4*t-1920*d,R,pts)
    print(label,bits,'all planes',n,'vertices',len(V),'receiver tests',count,flush=True)
    return len(V),count

if __name__=='__main__':
    plane()
    diagonal()
    stats=[family('G')]+[family('H',u) for u in product((0,1),repeat=2)]+[family('I')]
    print('PASS',sum(a for a,b in stats),'parameter vertices,',sum(b for a,b in stats),'receiver tests')

