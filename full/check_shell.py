"""Exact, finite cross-checks for the two shell arguments."""
from itertools import product,combinations

def need(z,reason):
    if not z:raise ArithmeticError(reason)
def dist(p,q=(0,0)):
    return abs(p[0]-q[0])+abs(p[1]-q[1])
def shell(k):
    return {(x,y) for x in range(-k,k+1) for y in {abs(x)-k,k-abs(x)}}
def price(r,a,others):
    if a<r-1:return 0
    want = max(0,a+sum(others)-r)
    if r==4:return min(a-2,want)
    if len(others)==1 and others[0]>=2:return a-1.5
    return min(a-1,want)
def budget(r):
    # Exhaust small receiver multisets, including monotonicity in each
    # of the two signals used for the pair reduction.
    tests=0
    for a in range(r-1,r+1):
        for b in range(1,r+1):
            v=price(r,a,[b])
            for i in range(a,r+1):
                for j in range(b,r+1):need(price(r,i,[j])>=v,(r,a,b,i,j))
    for size in range(1,7):
        for row in product(range(1,r+1),repeat=size):
            charges=[price(r,a,row[:i]+row[i+1:])for i,a in enumerate(row)]
            need(sum(charges)<=max(sum(row)-r,0),(row,charges))
            for b in range(1,r+1):
                need(charges[0]<=price(r,row[0],row[1:]+(b,)),(row,b))
            tests+=1
    return tests
def score(k,r,satellites):
    t=k+r-1
    def sig(p,q=(0,0)):return min(r,max(0,t-dist(p,q)))
    out={}
    for j in range(k+1):
        for p in shell(j):
            out[p]=price(r,sig(p),[sig(p,q) for q in satellites if sig(p,q)])
    return out
def credit(k,r,q):
    return sum(score(k,r,[q]).values())

def check_minima():
    expected = {(3,3):[22,22,16,13.5], (3,4):[41,37.5,27,19.5,12],
                (4,2):[18,13,10,4], (4,3):[38,31,26,16,10]}
    for (r,k),row in expected.items():
        minima = []
        for d in range(1,k+r-1):
            offsets = shell(d)
            if (r,k)==(3,3):
                offsets = {(x,y) for x,y in offsets if abs(abs(x)-abs(y))<=1}
            minima.append(min(credit(k,r,q) for q in offsets))
        need(minima==row,('minima',r,k,minima))
        print('Minimum pair credits',r,k,minima)
    need(credit(2,4,(2,2))==8,'special pair')

def verify(k,r):
    D=2*k+r-2
    def rich(q):
        if r==3:
            return dist(q)<=k+1 and (k>=4 or min(abs(q[0]),abs(q[1]))>=dist(q)//2)
        return dist(q)<=k+1 or (k>=3 and dist(q)==k+2) or (abs(q[0])==abs(q[1])==2)
    pt=0
    for n in range(1,D):
        for x in range(n//2+1):
            q=n-x,x
            paid=credit(k,r,q)
            if rich(q):
                need(paid>=(12 if r==3 else 8),('crowded',k,r,q,paid))
            if paid<=4:
                exceptions = {(D-1,0),(D-2,0),(D-2,1)}
                need(q in exceptions,('unexpected',k,r,q,paid))
            pt+=1
    # Test the uncovered end of a broken edge, without imposing its
    # predicted orientation or the spacing of the extra partners.
    triples=0
    for x in range(1,k+1):
        q=x,k+1-x
        pred=x-1,q[1]
        if x==1: pred=x,q[1]-1
        C=[z for z in shell(D) if dist(z,pred)<k+r-1 and dist(z,q)>k+r-3]
        need(len(C)==1,(k,r,q,C))
        for u,v in combinations([z for z in shell(D+1) if dist(z,q)<k+r-1],2):
            need(all(min(z)>0 for z in (C[0],u,v)),(q,u,v))
            need(any(rich((a[0]-b[0],a[1]-b[1])) for a,b in combinations(C+[u,v],2)),(q,C,u,v))
            triples+=1
    return pt,triples

def near(k,r):
    t=k+r-1
    D=2*k+r-2
    # Check credits away from each close tower, including all choices
    # of the other principal axis.
    tests=0
    for h,w in [((D-1,0),1.5 if r==3 else 2),((D-2,0),3 if r==3 else 4),
                ((D-2,1),3 if r==3 else 4)]:
        table=score(k,r,[h])
        need(sum(table.values())>=w,(k,r,h))
        for x,y in shell(1):
            if x==1 or (h!=(D-1,0) and (y==1 or (r==4 and y==-1))):continue
            for sg in [-1,1]:
                for i,j in [(k,1),(k-1,1),(k,0)]:
                    p=i*x+sg*j*y,i*y-sg*j*x
                    need(dist(p,h)>=t,('range',h,p))
                    tests+=1
            need(not table[k*x,k*y],('used axis',h,x,y))
    return tests

if __name__=='__main__':
    check_minima()
    for r in [3,4]:
        p=b=n=0
        for k in range(6-r,18):
            a,c=verify(k,r)
            p+=a
            b+=c
            n+=near(k,r)
        print('Demand',r,'receiver tuples',budget(r),'pairs',p,'breaks',b,'range tests',n)
    print('PASS')
