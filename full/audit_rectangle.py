"""All 34 choices on each residue representative, built on the whole board.

In the signal computation a digit of base 64 stores ONE phase. No carry
is possible (raw mass 19). Adding 29 sets the high bit exactly for a
receiver getting at least 3. Counts of occupied sites use ordinary loops.
"""
import json
from itertools import product
from pathlib import Path

def need(ok, why):
    if not ok:
        raise ArithmeticError(why)

ONE=sum(64**k for k in range(17))
def expand(bits,h):
    return sum(64**i for i in range(17) if bits>>((i+h)%17)&1)

def prepare(doc,rims):
    south,north,west,east=rims
    bulk=1+2**3+2**10
    fields={}
    for edge in (0,*rims):
        need(not edge&bulk and 0<=edge<2**17 and
             (not edge or bin(edge).count('1')==3),'edge')
        fields[edge]=[expand(edge|bulk,h) for h in range(17)]
    corners={}
    for a,b in product((-1,1),(-4,4)):
        key='%d,%d,%d,%d'%(a,b,south if b<0 else north,west if a>0 else east)
        cells=doc['corner'][key]
        need(len(cells)==17 and all(0<=v<2**36 for v in cells),key)
        for x,y in product(range(6),repeat=2):
            mask=sum(((v>>(6*x+y))&1)<<j for j,v in enumerate(cells))
            corners[a,b,x,y]=[expand(mask,h) for h in range(17)]
    return rims,fields,corners

def measure(m,n,data,signals=True):
    (south,north,west,east),fields,corners=data
    stride=m+4
    board=[0]*((n+4)*stride)
    for y in range(n):
        b,y0=(-4,0) if y<6 else (4,n-1)
        for x in range(m):
            a,x0=(1,0) if x<6 else (-1,m-1)
            i,j=abs(x-x0),abs(y-y0)
            if i<6 and j<6:
                v=corners[a,b,i,j][(x0-4*y0)%17]
            else:
                side=(south if not y else north if y==n-1 else
                      west if not x else east if x==m-1 else 0)
                v=fields[side][(x-4*y)%17]
            board[(y+2)*stride+x+2]=v
    if signals:
        for y in range(n):
            for x in range(m):
                i=(y+2)*stride+x+2
                value=3*board[i]
                for d in (1,-1,stride,-stride):
                    value+=2*board[i+d]+board[i+2*d]
                for d in (stride,-stride):
                    value+=board[i+d+1]+board[i+d-1]
                need((value+29*ONE)&(32*ONE)==32*ONE,(x,y,m,n))
    totals=[0]*17
    for v in board:
        while v:
            digit=v&-v
            totals[(digit.bit_length()-1)//6]+=1
            v-=digit
    return totals

def main():
    doc=json.loads(Path(__file__).with_name('corners.json').read_text())
    patterns=[prepare(doc,row) for row in doc['sets']]
    need(doc['size']==6 and len(patterns)==2,'schema')
    largest=-10**9
    for m,n in product(range(16,33),repeat=2):
        best=m*n
        for pat in patterns:
            T=measure(m,n,pat)
            best=min(best,min(T))
            need([a+3*n+6 for a in T]==measure(m+17,n,pat,False),'width')
            need([a+3*m+6 for a in T]==measure(m,n+17,pat,False),'height')
        largest=max(largest,17*best-3*m*n-6*(m+n))
        if m==n==16:
            need(best==54,'two templates')
    need(largest==-34,largest)
    print('PASS all 9826 boards and 19652 one-period count increments, worst',largest)

if __name__=='__main__':
    main()

