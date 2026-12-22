"""Two cosets near the diagonal, C=960 and parameters J, lambda/4, t.
Uses the parameter-box intersection routine in check_cone.py.
"""
from itertools import product
from math import lcm
from fractions import Fraction as F
from pathlib import Path
import runpy

lib=runpy.run_path(str(Path(__file__).with_name('check_cone.py')))
value,vertices=lib['value'],lib['vertices']
indices=list(product(range(-2,3),repeat=2))

def verify(e,b):
    box=[(174,186),(0,F(5,2)),(312,320)]
    # For odd i-j, offset is (-e, 2b-e) in units of lambda/4.
    def lines(corners):
        for side in [0,1]:
            items={(0,e,0,240),(0,-e,0,-240)}
            for i,j in indices:
                s=1 if (i-j)%2 else -1
                for y in (-1,1):
                    f=[(2*j-2*i,-2*e*j-s*e,y,480*i),
                       (-i-j,-2*e*j+s*(2*b-e),y,480*i)][side]
                    if all(min(k*value(f,p)-240-p[1]*e for p in corners)<=0 for k in (-1,1)):
                        items.add(f)
            yield sorted(items)
    points=vertices(box,lines)
    if len(points)<8:raise ValueError('missing parameters')
    tests=0
    for params in points:
        scale=lcm(*(x.denominator for x in params))
        J,g,t=(int(z*scale) for z in params)
        C=960*scale
        R=240*scale+e*g
        p,q=C//2-J,C//2-2*J
        w,z=2*J-2*e*g,J+2*e*g
        if not(0<q<p and 0<z<w and p+z==2*R and q+w<=2*R):
            raise ArithmeticError('spans')
        centers=[]
        for i,j in indices:
            v=g if (i-j)%2 else -g
            centers.append((i*q+j*w-v*e,i*p-j*z+v*(2*b-e)))
        xy=[{-R,R}|{x+s*t for x in group for s in (1,-1) if abs(x+s*t)<=R}
            for group in zip(*centers)]
        for x,y in product(*xy):
            total=sum(max(0,t-max(abs(x-u),abs(y-v))) for u,v in centers)
            if total<4*t-C:raise ArithmeticError((params,e,b,x,y,total))
            tests+=1
    print('Bits',e,b,'PASS',tests,'receiver tests')

def small():
    strict=0
    for t in range(3,32):
        for r in range(2,t+1):
            C=4*t-r
            if C>=96:continue
            M,e=divmod(C,2)
            J=(3*M+e+4)//8
            L=3*M+e-4*J
            m=r//2
            a=(2*t-r)**2+m*m-(m+e)%2
            N=M+2*e
            d=(3*N+8)//16
            b=6*d*N-16*d*d-2*e*(M+1)
            if J*L<=max(a,b):continue
            # Reduce in the ORIGINAL integer grid modulo (L,0),(M-J,J).
            grid=[[0]*L for i in range(J)]
            for u,v in [(0,0),(2*M-2*J,2*M-3*J+J%2)]:
                if (u-v)%2:raise ArithmeticError('parity')
                X,Y=(u+v)//2,(u-v)//2
                for i in range(1-t,t):
                    for j in range(1-t+abs(i),t-abs(i)):
                        step,y=divmod(Y+j,J)
                        x=(X+i-step*(M-J))%L
                        grid[y][x]+=t-abs(i)-abs(j)
            low=min(map(min,grid))
            if (low<r)!=((t,r)==(6,6)):raise ArithmeticError((t,r,low))
            if low>=r:strict+=1
    print('PASS',strict,'small strict improvements and checked the (6,6) exception')

if __name__=='__main__':
    for e,b in product(range(2),repeat=2):verify(e,b)
    small()
