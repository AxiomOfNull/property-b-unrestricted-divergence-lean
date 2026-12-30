"""Compare the exported conclusion with a separate Mathlib-only proposition.
This check is supplementary and supplies no terms to the project."""
import argparse,hashlib,os,json,sys,subprocess,re,functools,array
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--consumer',default='.')
p.add_argument('--bin',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'))
p.add_argument('--objects',default='work/clean')
p.add_argument('--label',default='independent')
args=p.parse_args()
root=Path(__file__).resolve().parents[1]
os.chdir(root)
if not args.label.replace('_','').isalnum():raise ValueError('Invalid label')
lib=(Path(args.consumer)/'.lake/packages').resolve()
bin=Path(args.bin).resolve()
work=root/'work'
ref=work/'reference'
ref.mkdir(exist_ok=True,parents=True)
(ref/'Claim.lean').write_bytes((root/'reference/Claim.txt').read_bytes())
paths=[ref]+[d/".lake/build/lib/lean" for d in sorted(lib.iterdir()) if d.is_dir()]
env=os.environ.copy()
env.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='2',TEMP=str(work),TMP=str(work),TMPDIR=str(work))
def run(name,items,stdout=None):
    subprocess.run([bin/(name+('.exe' if os.name=='nt' else '')),*items],cwd=ref,
                    env=env,stdout=stdout,stderr=sys.stdout,check=True)
def require(x,msg):
    if not x: raise ValueError(msg)
run('lean',['-o','Claim.olean','Claim.lean'])
with (ref/'spec.ndjson').open('wb') as f:run('leanexport',['Claim','--','Expected'],f)

(ref/'Match.lean').write_text('import Claim\nimport IndependentSemanticAudit\n\ntheorem exact_claim : Expected := Independent.simultaneous\n#print axioms exact_claim\n',encoding='utf8')
env['LEAN_PATH']=os.pathsep.join(map(str,[ref,Path(args.objects).resolve(),*paths[1:]]))
run('lean',['Match.lean'])

def inspect(path,key,kind,field,main=False):
    digest=hashlib.sha256()
    names={0:()}
    levels={0:('zero',)}
    offsets=array.array('Q')
    ax=set()
    ds={}
    pos=0
    with path.open('rb') as f:
        for line in f:
            digest.update(line)
            j=json.loads(line)
            if 'ie' in j:
                require(len(offsets)==j['ie'],'expression index')
                offsets.append(pos)
            elif 'in' in j:
                v=j.get('str',j.get('num'))
                names[j['in']]=names[v['pre']]+(v.get('str',v.get('i')),)
            elif 'il' in j:
                index=j.pop('il')
                (op,x),=j.items()
                if op=='param':val=names[x]
                elif op=='succ':val=levels[x]
                elif op in ('max','imax'):val=[levels[t] for t in x]
                else:raise ValueError(op)
                levels[index]=(op,val)
            elif 'meta' not in j and 'inductive' not in j:
                (tag,v),=j.items()
                name='.'.join(map(str,names[v['name']]))
                if tag=='axiom':ax.add(name)
                ds[name]=(tag,v)
            pos+=len(line)
        print(path.name,'SHA256',digest.hexdigest())
        print('Axioms in export',sorted(ax))
        require(ax<={'propext','Classical.choice','Quot.sound'},'unexpected exported postulate')
        if main:
            for n in ['Barrier.two_tests','Barrier.erdos901','Barrier.erdos629','Barrier.flagship',
                      'Independent.simultaneous','Independent.strict_minima','Independent.numbered_divergence']:
                require(ds[n][0]=='thm' and 'value' in ds[n][1],'missing theorem '+n)
            print('Seven requested roots found as theorems with proof values.')
        require(ds[key][0]==kind and not ds[key][1]['levelParams'],'unexpected root kind')
        @functools.lru_cache(None)
        def expr(i):
            f.seek(offsets[i])
            j=json.loads(f.readline())
            require(j.pop('ie')==i,'expression lookup')
            (op,v),=j.items()
            if op in ('natVal','bvar','strVal'):return (op,v)
            if op=='sort':return (op,levels[v])
            if op=='const':
                name=names[v['name']]
                if not main and name==('Expected','_proof_1'):
                    require(not v['us'] and ds['Expected._proof_1'][0]=='thm','unexpected helper')
                    print('Expanding actual exported proof value of Expected._proof_1 (instance for numeral 2)')
                    return expr(ds['Expected._proof_1'][1]['value'])
                return (op,name,[levels[u] for u in v['us']])
            if op=='app':return (op,expr(v['fn']),expr(v['arg']))
            if op in ('lam','forallE'):return (op,v['binderInfo'],expr(v['type']),expr(v['body']))
            if op=='proj':return (op,names[v['typeName']],v['idx'],expr(v['struct']))
            if op=='letE':return (op,v['nondep'],expr(v['type']),expr(v['value']),expr(v['body']))
            raise ValueError(op)
        term=expr(ds[key][1][field])
        print(key,field,'resolved expression hash',hashlib.sha256(json.dumps(term).encode()).hexdigest())
        return term
a=inspect(ref/'spec.ndjson','Expected','def','value')
b=inspect(work/(args.label+'.ndjson'),'Independent.simultaneous','thm','type',True)
require(a==b,'Claim differs')
print('PASS. Exported type agrees with the Mathlib-only claim up to binder names and expansion of the reference numeral helper.')
