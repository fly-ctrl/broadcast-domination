"""Two exact endpoint checks for the second plane lattice in Section 20."""
from collections import Counter
from itertools import product

def manuscript():
    # Vertices of the support-line arrangement, with (10,4), (-6,12).
    for t in (10,11):
        eps=t-10
        sums=[0]*36
        for i,j in product(range(-5,6),repeat=2):
            a,b=2*i+eps,2*j+eps
            sums[(5*j-2*i)%36]+=max(0,t-max(abs(a),abs(b)))
        other=({0}|{s*k%36 for s in (-1,1) for k in (1,2,3,4,6,7,8,9,12,14)}
               if t==10 else {3,9,24,30})
        if sums!=[4*t-32+2*(j in other) for j in range(36)]:
            raise ArithmeticError((t,sums))
        print('T',t,'36 classes, minimum',min(sums),'exceptions',sorted(other))

# Columns (15,6), (-9,18) have determinant 324.
def residue(u,v):
    return (18*u+9*v)%324,(-6*u+15*v)%324

def verify():
    # The classes are distinguished by the adjugate matrix.
    domain={}
    for u,v in product(range(36),repeat=2):
        domain.setdefault(residue(u,v),(u,v))
    if len(domain)!=324:raise ArithmeticError('incomplete set')
    for t in (15,16):
        totals=Counter()
        for u,v in domain.values():
            w=0
            for i,j in product(range(1-t,t),repeat=2):
                if residue(u+i,v+j)==(0,0):
                    w+=t-max(abs(i),abs(j))
            if w<4*t-48:raise ArithmeticError((u,v,w))
            totals[w]+=1
        print('Strength',t,'classes',sum(totals.values()),'signals',sorted(totals.items()))
    print('PASS both endpoints')
if __name__=='__main__':
    manuscript()
    verify()
