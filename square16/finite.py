"""Check a finite (3,3) broadcast from a literal ASCII matrix, by direct propagation."""
from collections import Counter
from pathlib import Path
import sys
def check(filename):
    rows = Path(filename).read_text().splitlines()
    m,n = len(rows),len(rows[0])
    if min(m,n)<16 or any(len(row)!=n or set(row)-set('.#') for row in rows):
        raise ValueError('not an admissible rectangular grid')
    towers = {(x,y) for x in range(n) for y in range(m) if rows[y][x]=='#'}
    paid = Counter()
    for x,y in towers:
        for i in range(-2,3):
            for j in range(-2,3):
                if 0<=x+i<n and 0<=y+j<m and abs(i)+abs(j)<=2:
                    paid[x+i,y+j] += 3-abs(i)-abs(j)
    old = (m+2)*(n+2)//5-4
    if len(paid)!=m*n or min(paid.values())<3 or len(towers)>=old:
        raise ArithmeticError((len(towers),old,len(paid),min(paid.values())))
    print(m,n,'towers',len(towers),'published expression',old)
    print('Signal distribution',sorted(Counter(paid.values()).items()))
if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('16.txt'))
