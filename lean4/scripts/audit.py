"""Enumerate the public theorem declarations and check the output of #print axioms."""
from pathlib import Path
import re,sys
def statements():
    for path in sorted(Path('Broadcast').glob('*.lean')):
        stack=[]
        src=path.read_text()
        if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|run_tac|run_elab)\b',src):
            raise SystemExit('forbidden marker in '+path.name)
        for line in src.splitlines():
            if (m:=re.match(r'^namespace (\S+)',line)): stack.append(m[1])
            if re.match(r'^end \S+',line): stack.pop()
            if (m:=re.match(r'^(?:@\[.*?\] )?(?:theorem|lemma) ([^\s({:]+)',line)):
                yield '.'.join([*stack,m[1]])
names=list(statements())
s='import Broadcast\n\n'+''.join('#print axioms '+n+'\n' for n in names)
if len(sys.argv)==1:
    Path('Audit.lean').write_text(s)
else:
    if not names or len(set(names))!=len(names) or Path('Audit.lean').read_text()!=s:
        raise SystemExit('missing, duplicate or stale public declarations')
    log=Path(sys.argv[1]).read_text()
    ok=set()
    for n in names:
        m=re.search(r"'"+re.escape(n)+r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)
        if not m: raise SystemExit('missing result for '+n)
        if m[1]:
            deps={d.strip() for d in m[1].split(',')}
            if deps-{'propext','Classical.choice','Quot.sound'}: raise SystemExit('unexpected axiom for '+n)
            ok|=deps
    print('checked',len(names),'public declarations. Union:',', '.join(sorted(ok)))
