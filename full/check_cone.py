"""A three-parameter continuum of covering lattices, normalized by C=960.
Split edges of the parameter box successively at comparisons of support lines.
Independent of any tower-finding or numerical optimization algorithm.
"""
from itertools import product,combinations
from fractions import Fraction as F
from math import lcm

# A position is ax+by+cz+d in coordinates (p,h,t).
def value(line,point):
    a,b,c,d=line
    x,y,z=point
    return a*x+b*y+c*z+d
def sub(u,v):
    return tuple(a-b for a,b in zip(u,v))
def parallel(f,g):
    return all(f[i]*g[j]==f[j]*g[i] for i,j in combinations(range(3),2))
def cut(u,v,a,b):
    return tuple((a*y-b*x)/(a-b) for x,y in zip(u,v))

def lines(corners):
    # ALL 25 towers, retaining positions on or potentially inside the square.
    for side in [0,1]:
        items={(0,0,0,240),(0,0,0,-240)}
        for i,j,s in product(range(-2,3),range(-2,3),(-1,1)):
            f=[(i+j,j,s,-480*j),(2*i-2*j,-i,s,960*j-480*i)][side]
            values=[value(f,p) for p in corners]
            if min(values)<=240 and max(values)>=-240:
                items.add(f)
        yield sorted(items)

def vertices(box=None,make_lines=lines):
    corners=list(product([F(270),F(330)],[F(0),F(15)],[F(312),F(320)]))
    faces=[(1,0,0,-270),(1,0,0,-330),(0,1,0,0),(0,1,0,-15),
           (0,0,1,-312),(0,0,1,-320)]
    if box is not None:
        corners=list(product(*[tuple(map(F,ends)) for ends in box]))
        faces=[tuple(int(i==j) for j in range(3))+(-end,)
               for i,ends in enumerate(box) for end in ends]
    seen=set(corners)
    tight={p:set(i for i,f in enumerate(faces) if value(f,p)==0) for p in corners}
    for family in make_lines(corners):
        for f,g in combinations(family,2):
            h=sub(f,g)
            values=[value(h,p) for p in corners]
            if min(values)>=0 or max(values)<=0:continue
            # Multiple copies of the same comparison are irrelevant.
            if any(parallel(h,u) and all(h[i]*u[3]==u[i]*h[3] for i in range(3))
                   for u in faces):continue
            scores={p:value(h,p) for p in seen}
            added=set()
            for u,a in scores.items():
                if a<=0:continue
                for v,b in scores.items():
                    if b>=0:continue
                    common=tight[u]&tight[v]
                    if any(not parallel(faces[i],faces[j]) for i,j in combinations(common,2)):
                        added.add(cut(u,v,a,b))
            for p,w in scores.items():
                if not w:tight[p].add(len(faces))
            faces.append(h)
            for p in added-seen:
                tight[p]={i for i,f in enumerate(faces) if value(f,p)==0}
            seen.update(added)
    print('Cutting planes including faces',len(faces),'parameter vertices',len(seen))
    return sorted(seen)

def examine(params):
    d=lcm(*(x.denominator for x in params))
    p,h,t=(int(x*d) for x in params)
    C=960*d
    q=2*p-C//2-h
    z=C//2-p-h
    w=C-2*p
    if not (0<q<p and 0<z<w and p+z==q+w==C//2-h):
        raise ArithmeticError(params)
    centers=[(i*p-j*z,i*q+j*w) for i,j in product(range(-2,3),repeat=2)]
    coord=[]
    for row in zip(*centers):
        coord.append({-C//4,C//4}|{x+s*t for x in row for s in (-1,1) if abs(x+s*t)<=C//4})
    for x,y in product(*coord):
        signal=sum(max(0,min(t-abs(u-x),t-abs(v-y))) for u,v in centers)
        if signal<4*t-C:raise ArithmeticError((params,x,y,signal))
    return len(coord[0])*len(coord[1])

if __name__=='__main__':
    points=vertices()
    count=sum(examine(v) for v in points)
    if len(points)<8:raise ArithmeticError('missing corners')
    print('PASS all',count,'receiver tests')
