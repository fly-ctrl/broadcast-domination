"""Two translates on the diagonal t=r. See the continuation proof.
Checks all the finite endpoints in full integer squares, including the
parity class not used by the original grid. No numerical library.
"""
from itertools import product

def need(condition,detail):
    if not condition: raise ArithmeticError(detail)

def vectors(t):
    k,e=divmod(t,2)
    d=(k+4-4*e)//8 if t!=6 else 1
    a=5*k-4*d
    def rotate(x,y):return x+y,x-y
    return a,rotate(2*k-d,k+d+e),rotate(3*k+k//2-2*d,(k+1)//2)

def pattern(t,keys):
    a,(b,c),(d,e)=vectors(t)
    return [(i*a+j*b+h*d,i*a+j*c+h*e) for i,j,h in keys]

def keys(s):
    seq=list(product(range(-5,6),range(-5,6),range(2)))
    selected=set()
    for t in (s,16):
        a=vectors(t)[0]
        selected.update(k for k,(u,v) in zip(seq,pattern(t,seq)) if max(abs(u),abs(v))<=t+a)
    return sorted(selected)

def order(s,indices):
    start=s+48
    for c in (0,1):
        def lines(t):
            a=vectors(t)[0]
            return [-a,a]+[p[c]+off for p in pattern(t,indices) for off in (-t,t)]
        entries=sorted(zip(lines(16),lines(start)))
        for j in range(1,len(entries)):
            need(entries[j-1][1]<=entries[j][1],('order conflict',s,c,j))

def direct(t,indices):
    a,(b,c),(d,e)=vectors(t)
    T=pattern(t,indices)
    need(len(set(T))==len(T) and max(abs(b),abs(c))<=a,(t,'domain'))
    # Accumulate by towers, testing every integer point in the square.
    n=2*a+1
    values=[[0]*n for _ in range(n)]
    for u,v in T:
        for x in range(max(-a,u+1-t),min(a,u+t-1)+1):
            row=values[x+a]
            for y in range(max(-a,v+1-t),min(a,v+t-1)+1):
                row[y+a]+=t-max(abs(x-u),abs(y-v))
    low=min(map(min,values))
    need(low>=t,('gap',t,low))
    return n*n

if __name__=='__main__':
    total=0
    for s in range(4,24):
        I=keys(s)
        if s<8:
            total+=direct(s,I)
        else:
            order(s,I)
            total+=direct(16,I)
            for j in range(4):
                total+=direct(s+16*j,I)
    print('PASS 16 compatible line orders and four small cases')
    print('Endpoint checks, including repeated slope tests',total)
