"""Exact interval proof for unit strength and demand among plane lattices.
Each box contains real parameters. No floating point arithmetic or sampling
of the parameter values. Compare the projection bounds in the manuscript.
"""
from itertools import product
from collections import Counter

S=8192
probes=[(i*(S//32),j*(S//32)) for i,j in
        [(0,16),(-9,18),(6,24),(-14,0),(0,32),(16,0),(14,14),(14,-14),(0,8)]]
lists=[{(0,0),(1,0),(-1,0),(0,1)},
       {(0,0),(-1,0),(0,1),(1,1)},
       {(0,0),(1,0),(0,1),(1,1)}]

def multiple(interval,i):
    a,b=interval
    return (i*a,i*b) if i>=0 else (i*b,i*a)

def images(box):
    p,q,z,w=box
    for i,j in product(range(-8,9),range(-3,4)):
        u,v=multiple(p,i)
        a,b=multiple(z,-j)
        x0,x1=u+a,v+b
        if x0>=2*S or x1<=-2*S: continue
        u,v=multiple(q,i)
        a,b=multiple(w,j)
        y0,y1=u+a,v+b
        if y0>=2*S or y1<=-2*S: continue
        yield (i,j),x0,x1,y0,y1

def reason(box):
    (p,P),(q,Q),(z,Z),(w,W)=box
    if p>W or q>P or z>P: return 'ordering'
    if 64*(P*W+Q*Z)<81*S*S or 3*(p*w+q*z)>4*S*S: return 'area'
    proved=[2*P+W<=3*S,2*(Q+W)<=3*S,P+Q+Z+W<=3*S]
    if all(proved):return 'three inequalities'
    centers=list(images(box))
    for x,y in probes:
        possible=set()
        total=0
        for ij,a,b,c,d in centers:
            gap=max(0,a-x,x-b,c-y,y-d)
            if gap<S:
                possible.add(ij)
                total+=S-gap
        if total<S: return 'signal'
        # The four signed distances in each list are lower bounds for
        # the four actual distances. Each must be <= S throughout the box.
        rows=[(y,P-x,P+x,W-y),
              (y,Q+y,W-y,Q+W-y),
              (y,P-x,Z+x,Q+W-y)]
        for i,row in enumerate(rows):
            if max(row)<=S and possible<=lists[i]:proved[i]=True
        if all(proved):return 'three inequalities'
    return None

def check():
    todo=[((S//4,S),(0,S),(0,S),(S//4,17*S//4))]
    counts=Counter()
    while todo:
        box=todo.pop()
        how=reason(box)
        if how:
            counts[how]+=1
            continue
        counts['split']+=1
        k=max(range(4),key=lambda j:box[j][1]-box[j][0])
        a,b=box[k]
        if b-a<=1:raise ArithmeticError(('unresolved',box))
        middle=(a+b)//2
        for interval in ((a,middle),(middle,b)):
            todo.append(box[:k]+(interval,)+box[k+1:])
    if sum(counts.values())!=2*counts['split']+1:raise ArithmeticError('tree')
    print('Closed boxes',dict(counts),'total nodes',sum(counts.values()))
    print('PASS all real parameters')
if __name__=='__main__':
    check()
