"""Recheck the board and run two exhaustive lower-bound calculations."""
from collections import Counter
from pathlib import Path
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
board = root / '16.txt'

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def measure(rows):
    require(len(rows) == 16 and all(len(r)==16 and set(r)<=set('.#') for r in rows), 'board format')
    sites = [(x,y) for y,row in enumerate(rows) for x,c in enumerate(row) if c=='#']
    signal = Counter(sum(max(0,3-abs(i-x)-abs(j-y)) for x,y in sites)
                     for i in range(16) for j in range(16))
    return len(sites),signal

def run(args, expected):
    p = subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True, cwd=root)
    print(p.stdout, end='', flush=True)
    for line in expected:
        require(line in p.stdout.splitlines(), 'unexpected output, missing '+line)

rows = board.read_text(encoding='ascii').splitlines()
require(measure(rows)==(53,{3:141,4:95,5:16,6:4}), 'witness mismatch')
for y,row in enumerate(rows):
    for x,c in enumerate(row):
        if c=='#':
            removed = rows.copy()
            removed[y] = row[:x]+'.'+row[x+1:]
            require(min(measure(removed)[1])<3, 'single deletion still feasible')
print('Board and all 53 single-deletion tests passed.',flush=True)
run([sys.executable,'-I','-B','finite.py','16.txt'],['16 16 towers 53 published expression 60'])
if sys.argv[1:]==['--board-only']:
    sys.exit(0)
require(len(sys.argv)==1,'usage: verify.py [--board-only]')
checks = {
    'square16':['PASS positive control on 53-tower board',
                'All ordered triples 455958, locally feasible 399668, completion nodes 1928559138',
                'PASS at least 53 towers required'],
    'square16-audit':['53-tower witness and positive completion passed',
                      'halves 27581 triples 455958 viable 399668 nodes 1299242970',
                      'No completion at budget 52.']
}
with tempfile.TemporaryDirectory() as tmp:
    for name, lines in checks.items():
        exe = Path(tmp).resolve()/name
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                        root/(name+'.cpp'),'-o',exe],check=True)
        run([exe,board],lines)
print('PASS both exhaustive searches and the witness agree on 53.')
