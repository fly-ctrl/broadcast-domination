"""Direct finite verification in original coordinates plus checks of all local types.
Uses only the standard library. Run with python3 -I -B check_family.py.
"""
from collections import Counter
from itertools import product,permutations

def need(test,data):
    if not test: raise ValueError(data)

def F(r):
    m=r//2
    return m*m-((r-m)%2)

def symbols():
    # Index quadrants by the signs of their coordinates. Assign one of the
    # four rays per quadrant. Check parity at aligned corners using doubled coordinates.
    signs=list(product((-1,1),repeat=2))
    orders=0
    cases=0
    for rays in permutations(((0,-1),(0,1),(1,-1),(1,1))):
        if any(s[i]!=e for (i,e),s in zip(rays,signs)): continue
        orders+=1
        for D in (0,1):
            # 2x,2y of the inward corner relative to each center are -sign*D.
            for coord in product(range(D,4,2),repeat=4):
                # aligned seams. positions L,U,B,T mod 4, in doubled coordinates
                side=dict(zip(((0,-1),(0,1),(1,-1),(1,1)),coord))
                corners={}
                for s in signs:
                    i,e=rays[signs.index(s)]
                    # share horizontal endpoint with the other on the same row,
                    # and vertical endpoint on the same column
                    pair=[]
                    for k in (0,1):
                        along=[a for a in signs if a[1-k]==s[1-k]]
                        ends=[rays[signs.index(a)] for a in along if rays[signs.index(a)][0]==k]
                        need(len(ends)==1,along)
                        pair.append(side[ends[0]])
                    corners[s]=tuple(pair)
                if any((x+sx*D-y-sy*D)%4 for (sx,sy),(x,y) in corners.items()):continue
                L,U,B,T=coord
                need((U-L)%4==(T-B)%4==2*D,coord)
                if D:need((L-B)%4==2,coord)
                cases+=1
    need(orders==2 and cases==8,(orders,cases))
    print('cyclic assignments',orders,'aligned residues',cases)

def direct(t,r,a,b):
    # Independent generators in x,y. Never draw the proof's squares.
    p,q=t-(r-b)//2,t-(r+b)//2
    c,d=t-(r+a)//2,-t+(r-a)//2
    index=q*c-p*d
    counts=Counter()
    for x in range(1-t,t):
        for y in range(1-t+abs(x),t-abs(x)):
            counts[(x*d-y*c)%index,(p*y-q*x)%index]+=t-abs(x)-abs(y)
    return index,min(counts.values()) if len(counts)==index else 0

def finite():
    tests=0
    for r in range(2,65):
        pairs=[(i,j) for i in range(r%2,r+1,2) for j in range(r%2,r+1-i,2)]
        best=max(i*j for i,j in pairs)
        need(best==F(r) and F(r+2)>best,r)
        a,b=min((i,j) for i,j in pairs if i*j==best)
        for t in range(r,65):
            index,signal=direct(t,r,a,b)
            need(signal>=r and 2*index==(2*t-r)**2+best,(t,r,a,b,index,signal))
            tests+=1
    print('direct integer-grid checks at all 2 <= r <= t <= 64:',tests)
    for t,r,a,b in [(5,4,2,2),(7,4,2,2),(12,4,4,4),(8,5,3,3)]:
        i,s=direct(t,r,a,b)
        need((s>=r)==(a+b<=r),(t,r,a,b,i,s))
        print('t,r,a,b',t,r,a,b,'index',i,'min',s)
    print('PASS including controls')

if __name__=='__main__':
    symbols()
    finite()
