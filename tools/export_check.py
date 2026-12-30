"""Export only the final theorems with their transitive dependencies.
No proof is read from this export by the Lean development."""
from pathlib import Path
import argparse, os, sys, hashlib, json, subprocess, time
p=argparse.ArgumentParser()
p.add_argument('--consumer',default='.')
p.add_argument('--bin',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'))
p.add_argument('--objects',default='work/clean')
p.add_argument('--label',default='independent')
p.add_argument('checks',nargs='+',choices=['export','nanoda','paranoid','lean4lean','con-leche','con-ron'])
args=p.parse_args()
root=Path(__file__).resolve().parents[1]
os.chdir(root)
work=root/'work'
if not args.label.replace('_','').isalnum(): raise ValueError('Invalid label')
out=work/(args.label+'.ndjson')
lib=(Path(args.consumer)/'.lake/packages').resolve()
toolchain=Path(args.bin).resolve()
obj=Path(args.objects).resolve()
if not (obj/'IndependentSemanticAudit.olean').exists(): raise RuntimeError('Compile IndependentSemanticAudit first')
env=os.environ.copy()
paths=[obj]+[d/".lake/build/lib/lean" for d in sorted(lib.iterdir()) if d.is_dir()]
env.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='2',LEAN_ABORT_ON_PANIC='1',
           TEMP=str(work),TMP=str(work),TMPDIR=str(work))
def digest(f):
    h=hashlib.sha256()
    with f.open('rb') as inp:
        for data in iter(lambda:inp.read(1024*1024),b''): h.update(data)
    return h.hexdigest()
def call(name,cmd,binary=None):
    path=toolchain/(name+('.exe' if os.name=='nt' else ''))
    print('Tool',name,'SHA256',digest(path),flush=True)
    started=time.monotonic()
    ret=subprocess.run([str(path),*map(str,cmd)],cwd=work,env=env,stdout=binary,stderr=sys.stdout if binary else subprocess.STDOUT)
    print(name,'exit',ret.returncode,round(time.monotonic()-started,1),'seconds',flush=True)
    if ret.returncode: sys.exit(1)
targets=['Barrier.two_tests', 'Barrier.unrestricted', 'Barrier.erdos901', 'Barrier.erdos629', 'Barrier.flagship', 'Independent.simultaneous', 'Independent.strict_minima', 'Independent.numbered_divergence', 'Literature.review', 'Literature.attained']
print('Objects',args.objects,'Label',args.label,flush=True)
for task in args.checks:
    if task=='export':
        print('Roots',*targets,flush=True)
        with out.open('wb') as f: call('leanexport',['Validation','--',*targets],f)
    print(out.name,out.stat().st_size,'bytes SHA256',digest(out),flush=True)
    if task=='nanoda':
        cfg=work/(args.label+'_nanoda.json')
        cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(out),
            permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,
            num_threads=2,nat_extension=True,string_extension=True)),encoding='utf8')
        call('nanoda_bin',[cfg])
    elif task=='paranoid':call('leanchecker-paranoid',['--from-export',out])
    elif task=='lean4lean':call('lean4lean',['--import',out])
    elif task.startswith('con-'):call(task,[out])
