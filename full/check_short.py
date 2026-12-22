"""Direct strength two classifications on candidate tori and small upper bounds."""
from itertools import product

def check(valid,detail):
    if not valid:
        raise ArithmeticError(detail)

def uniform(n,r,template):
    points=list(product(range(n),repeat=2))
    models={frozenset((x,y) for x,y in points if template(a*x+i,b*y+j))
            for i,j in points for a,b in product((-1,1),repeat=2)}
    models|={frozenset((y,x) for x,y in M) for M in models}
    solutions=set()
    for m in range(1<<(n*n)):
        S=frozenset(p for i,p in enumerate(points) if m>>i&1)
        if 6*len(S)!=n*n*r:continue
        if all(2*int((x,y) in S)+sum(((x+a)%n,(y+b)%n) in S
                   for a,b in [(-1,0),(1,0),(0,-1),(0,1)])==r for x,y in points):
            solutions.add(S)
    check(solutions==models and solutions,(n,r,len(models),len(solutions)))
    print('Strength 2. Demand',r,'period',n,'models',len(solutions))

def standard(t,r):
    cap=(2*t**3+t)//(3*r)
    for d in range(cap,0,-1):
        for e in range(d):
            a=[0]*d
            for x,y in product(range(1-t,t),repeat=2):
                a[(x-e*y)%d]+=max(0,t-abs(x)-abs(y))
            if min(a)>=r:return d,e

if __name__=='__main__':
    uniform(3,2,lambda x,y:(x-y)%3==0)
    uniform(3,4,lambda x,y:(x-y)%3!=0)
    uniform(4,3,lambda x,y:(x-2*y)%4 in (0,1))
    values=[sum(max(0,3-abs(r-x)-abs(y)) for x,y in product(range(-3,12),range(-2,3))
                if (x-2*y)%9 in (0,4)) for r in range(9)]
    check(values==[4,4,6,4,4,4,4,4,4],values)
    print('Strength 3, demand 4, cyclic signals',values)
    for t,r,w in [(2,3,1),(2,4,1),(3,4,4)]:
        d,e=standard(t,r)
        check(d==w,(d,e))
        print('Best standard pattern',t,r,d,e)
