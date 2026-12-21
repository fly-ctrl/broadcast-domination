"""Optional arithmetic checks for the two grid comparisons."""
from collections import Counter

def require(ok, message):
    if not ok:
        raise ArithmeticError(message)

# Every receiver class has a representative (i, 0).
def total(i):
    return sum(max(0,3-abs(dx)-abs(dy))
               for dx in range(-2,3) for dy in range(-2,3)
               if (i+dx-4*dy)%17 in (0,3,10))

signals = [total(i) for i in range(17)]
require(signals == [4]*5+[3]*11+[4], 'residue totals')
print('Signals by residue', signals)

# In original coordinates the two basis columns form a matrix M with
# M*M = D*I. Two offsets are in the same coset iff M times their
# difference vanishes modulo D. Accumulate the signal kernel by coset.
for t in range(3,25):
    s = t-1
    D = 2*(s*s+1)
    count = Counter()
    for x in range(-t,t+1):
        for y in range(-t+abs(x),t-abs(x)+1):
            key = (((s+1)*x+(s-1)*y)%D,((s-1)*x-(s+1)*y)%D)
            count[key] += t+1-abs(x)-abs(y)
    require(len(count)==D and min(count.values())>=4, ('lattice',t))
    budget = sum(min(2,max(0,t-abs(x)-abs(y)))
                 for x in range(-t,t+1) for y in range(-t,t+1))
    require(budget==4*s*s+2 and budget<2*D, ('comparison',t))
print('PASS all grid cosets for t = 3 through 24. See the paper for the general proof.')
