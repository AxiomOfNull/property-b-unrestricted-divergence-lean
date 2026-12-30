"""Fail closed on incomplete clean compilation or incomplete replay."""
from collections import Counter
from pathlib import Path
import re,sys,json
def need(p,msg):
    if not p: raise ValueError(msg)
log=Path(sys.argv[1]).read_text(encoding='utf-8')
src=[p.with_suffix('').as_posix().replace('/','.') for pat in
     ['*.lean','Barrier/*.lean','Asymptotic/*.lean','EXPERIMENTS/*.lean'] for p in Path('.').glob(pat)]
done=re.findall(r'(?m)^([\w.]+) 0 [0-9.]+$',log)
need(Counter(src)==Counter(done) and len(src)==406,'incomplete fresh source compilation')
for token in ['406 modules built','replaying Validation with --fresh','Checker exit 0','Fresh replay OK Validation']:
    need(token in log,token)
rows=[s.split('\t') for s in log.splitlines() if s.startswith('PB-DECL\t')]
allow={'propext','Quot.sound','Classical.choice'}
for r in rows:need(set(r[4].split(','))- {''} <= allow,r[3])
need(len(rows)==4965 and sum(r[2]=='thm' for r in rows)==3582,'core audit counts')
for n in 'Barrier.two_tests Barrier.unrestricted Barrier.erdos901 Barrier.erdos629 Barrier.flagship Independent.simultaneous Independent.strict_minima Independent.numbered_divergence Literature.attained Literature.review'.split():
    m=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",log)
    need(m and set(m[1].split(', '))==allow,n)
print(json.dumps(dict(compiled=len(done),entries=len(rows),replay=True,roots=10)))
