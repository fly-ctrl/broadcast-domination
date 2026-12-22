"""Run the proof checks on copies in an empty working directory, offline."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

# Programs below are invoked directly, without shell expansion.
PROOF = """
finite.py 16.txt
square16.cpp 16.txt
cyclic.py
verify17.py
partition17.cpp shares.json
rigidity.py stars33.txt
partition34.cpp waste34.json stars34.txt
verify34.py waste34.json stars34.txt
verify4.py waste43.json
verify4.py waste.json
partition4.cpp waste43.json stars43.txt
partition4.cpp waste.json stars44.txt
rigidity4.py 3 stars43.txt
rigidity4.py 4 stars44.txt
rectangles.py
check_edges.py
partition_edge.cpp shares.json edge.json
check_plane.py
check_diagonal.py
check_cone.py
check_grid_lattice.py
check_pair.py
check_standard_cone.py
small_lattice.cpp
standard.py
"""
SUPPORT = """
check_family.py
check_geometry.py
check_shell.py
check_short.py
check_uniform.py
check_periodic.py
check_standard.py
check_residues.py
check_standard_classes.py
check_lattice.py
"""
AUDIT = """
audit_local.py ./audit_walk
audit_rectangle.py
audit_cells.py
audit_identities.py
audit_intervals.py
audit_hnf.cpp
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=('proof','support','audit'))
    parser.add_argument('--cxx', default=os.environ.get('CXX','c++'),
                        help='C++17 compiler executable')
    parser.add_argument('--no-spacing', action='store_true',
                        help='audit every normal form without the pair-bound screen')
    args = parser.parse_args()
    if args.no_spacing and args.only in ('proof','support'):
        parser.error('--no-spacing requires the audit or the complete run')
    if sys.version_info < (3,9):
        parser.error('requires Python 3.9 or later')
    source = Path(__file__).resolve().parent
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='broadcast-') as tmp:
        for f in sorted(source.iterdir()):
            if f.suffix in {'.cpp', '.py', '.json'} or f.name == '16.txt':
                shutil.copyfile(f, Path(tmp)/f.name)
        def run(argv):
            print('+', ' '.join(argv[1:] if argv[0]==sys.executable else argv), flush=True)
            subprocess.run(argv, check=True, cwd=tmp, stdin=subprocess.DEVNULL)
        built = set()
        checks = 0
        for label, block in [('proof', PROOF), ('support', SUPPORT), ('audit', AUDIT)]:
            if args.only and args.only != label:
                continue
            for line in block.strip().splitlines():
                name, *params = line.split()
                if name == 'audit_local.py':
                    if args.only is None:
                        for pair in ('33','34','43','44'):
                            path=Path(tmp)/('stars'+pair+'.txt')
                            if not path.is_file() or not path.stat().st_size:
                                raise RuntimeError('missing primary list for '+pair)
                    run([args.cxx,'-std=c++17','-O3','audit_walk.cpp','-o','./audit_walk'])
                if name.endswith('.py'):
                    run([sys.executable,'-I','-B',name,*params])
                else:
                    binary = './'+Path(name).stem
                    if name not in built:
                        run([args.cxx,'-std=c++17','-O3',name,'-o',binary])
                        built.add(name)
                    if name=='audit_hnf.cpp' and args.no_spacing:
                        params.append('--no-spacing')
                    run([binary,*params])
                checks += 1
        if not checks:
            parser.error('no checks selected')
        print('PASS',checks,'runs in %.1f s' % (time.monotonic()-start))

if __name__ == '__main__':
    main()

