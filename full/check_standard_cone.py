"""Third standard construction, Section 31. Reuse the edge subdivision of Section 25."""
from itertools import product
from pathlib import Path
from math import lcm
import runpy
lib=runpy.run_path(str(Path(__file__).with_name('check_cone.py')))
value,vertices=lib['value'],lib['vertices']

def lines(corners):
    # ALL 25 towers, retaining positions on or potentially inside the square.
    for side in [0,1]:
        items={(0,1,0,240),(0,-1,0,-240)}
        for i,j,s in product(range(-2,3),range(-2,3),(-1,1)):
            f=[(i+j,-j,s,-480*j),(2*i-2*j,-i,s,960*j-480*i)][side]
            values=[value(f,p) for p in corners]
            if min(values)<=250 and max(values)>=-250:
                items.add(f)
        yield sorted(items)

def examine(params):
    d=lcm(*(x.denominator for x in params))
    p,h,t=(int(x*d) for x in params)
    C=960*d
    q=2*p-C//2-h
    z=C//2-p+h
    w=C-2*p
    if not (0<q<p and 0<z<w and p+z==C//2+h and q+w==C//2-h):
        raise ArithmeticError(params)
    centers=[(i*p-j*z,i*q+j*w) for i,j in product(range(-2,3),repeat=2)]
    coord=[]
    for row in zip(*centers):
        coord.append({-C//4-h,C//4+h}|{x+s*t for x in row for s in (-1,1) if abs(x+s*t)<=C//4+h})
    for x,y in product(*coord):
        signal=sum(max(0,min(t-abs(u-x),t-abs(v-y))) for u,v in centers)
        if signal<4*t-C:raise ArithmeticError((params,x,y,signal))
    return len(coord[0])*len(coord[1])

if __name__=='__main__':
    points=vertices([(292,308),(0,5),(312,320)],lines)
    count=sum(examine(v) for v in points)
    if (len(points),count)!=(37,8152):raise ArithmeticError("unexpected size")
    print('PASS all',count,'receiver tests')
