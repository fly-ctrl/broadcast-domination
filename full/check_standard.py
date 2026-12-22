"""Recompute the diagonal standard-pattern optima by residue sums."""

def standard(t):
    # d <= M(t)/t. Each tower in a receiver's range is counted
    # by its actual displacement, even if residues coincide.
    cone=[(x,y,t-abs(x)-abs(y)) for x in range(1-t,t)
          for y in range(1-t+abs(x),t-abs(x))]
    for d in range((2*t*t+1)//3,0,-1):
        for e in range(d):
            counts=[0]*d
            for x,y,w in cone:counts[(x-e*y)%d]+=w
            if min(counts)>=t:return d,e

def denominator(t):
    k,e=divmod(t,2)
    d=1 if t==6 else (k+4-4*e)//8
    return (5*k-4*d)*(k+d+e)

if __name__=='__main__':
    expected=[5,10,14,22,29,39,49,62,73,89,104,124,137]
    for t in range(3,16):
        d,e=standard(t)
        if d!=expected[t-3]:raise ValueError((t,d,e))
        u,v=(17,3) if t==3 else (denominator(t),2)
        print('t',t,'best standard',d,e,'area per tower',u,'/',v,
              'strict' if u>d*v else 'tie' if u==d*v else 'weaker')
