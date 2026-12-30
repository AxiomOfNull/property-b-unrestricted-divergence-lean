"""Check named theorem nodes and proof indices in the actual checker input.
This structural check supplements type checking by independent proof checkers.
"""
import sys,json,hashlib,collections
from pathlib import Path
roots='Barrier.two_tests Barrier.unrestricted Barrier.erdos901 Barrier.erdos629 Barrier.flagship Independent.simultaneous Independent.strict_minima Independent.numbered_divergence Literature.review Literature.attained'.split()
path=Path(sys.argv[1])
names={0:''}
seen={}
ax=set()
counts=collections.Counter()
digest=hashlib.sha256()
expressions=0
def need(ok,msg):
    if not ok: raise ValueError(msg)
with path.open('rb') as stream:
    for line in stream:
        digest.update(line)
        o=json.loads(line)
        if 'in' in o:
            v=o.get('str',o.get('num'))
            p=names[v['pre']]
            names[o['in']]=(p+'.' if p else '')+str(v.get('str',v.get('i')))
        elif 'ie' in o:
            need(o['ie']==expressions,'expression index')
            expressions+=1
        elif 'il' in o: continue
        elif 'meta' in o: print('metadata',o['meta'])
        else:
            (tag,v),=o.items()
            counts[tag]+=1
            if tag not in ('inductive',):
                n=names[v['name']]
                if tag=='axiom':ax.add(n)
                if n in roots:
                    need(n not in seen and tag=='thm' and 0<=v['value']<expressions and
                         0<=v['type']<expressions and not v['levelParams'],n)
                    seen[n]=(v['type'],v['value'])
need(ax=={'Classical.choice','propext','Quot.sound'},'unexpected axioms')
need(set(seen)==set(roots),'missing roots')
print(json.dumps(dict(sha256=digest.hexdigest(),expressions=expressions,
     records=sum(counts.values()),counts=counts,axioms=sorted(ax),types_and_proofs=seen),indent=2))
