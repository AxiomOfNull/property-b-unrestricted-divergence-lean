"""Local Lean source build using only an existing pinned consumer's Mathlib cache."""
from pathlib import Path
import subprocess,sys,os,time,re,concurrent.futures,argparse,shutil
p=argparse.ArgumentParser()
p.add_argument('targets',nargs='*',default=['Validation'])
p.add_argument('--consumer',default='.')
p.add_argument('--bin',default=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'))
p.add_argument('--out',default='work/build')
p.add_argument('--jobs',default=3,type=int)
p.add_argument('--fresh',action='store_true')
p.add_argument('--replay',action='store_true')
p.add_argument('--log',default='logs/build.txt')
args=p.parse_args()
root=Path(__file__).resolve().parents[1]
os.chdir(root)
work=root/'work'
work.mkdir(exist_ok=True)
out=(root/args.out).resolve()
if work.resolve() not in out.parents:raise RuntimeError("Choose an output under work/")
out.mkdir(exist_ok=True,parents=True)
if args.fresh and list(out.rglob("*.olean")):raise RuntimeError("Choose a new build location")
lib=(Path(args.consumer)/".lake/packages").resolve()
bin=Path(args.bin).resolve()
if not (lib/"mathlib/.lake/build/lib/lean/Mathlib").is_dir():raise RuntimeError("Built mathlib missing")
paths=[out]+[d/".lake/build/lib/lean" for d in sorted(lib.iterdir()) if d.is_dir()]
env=os.environ.copy()
env.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="3",
           TMP=str(work),TEMP=str(work),TMPDIR=str(work))
start=time.monotonic()
(root/'logs').mkdir(exist_ok=True)
log=Path(args.log).open("x",encoding='utf-8')
def msg(*x):
 print(*x,flush=True)
 print(*x,file=log,flush=True)
def run(name,*args):
 exe=bin/(name+(".exe" if os.name=="nt" else ""))
 return subprocess.run([str(exe),*map(str,args)],env=env,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8")
v=run("lean","--version")
msg(v.stdout)
if '4.37.0-rc1' not in v.stdout:raise RuntimeError("Wrong toolchain")
def src(m):return Path(m.replace('.','/')+'.lean')
def obj(m):return out/(m.replace('.','/')+'.olean')
parents={}
def visit(m):
 if m in parents:return
 q=src(m).read_text(encoding='utf-8')
 parents[m]=[d for d in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',q,re.M) if src(d).is_file()]
 for dep in parents[m]:visit(dep)
for m in args.targets:visit(m)
def build(m):
 if obj(m).is_file() and obj(m).stat().st_mtime>max([src(m).stat().st_mtime]+[obj(d).stat().st_mtime for d in parents[m]]):return 'cached',''
 obj(m).parent.mkdir(parents=True,exist_ok=True)
 r=run("lean","-o",obj(m),src(m))
 return r.returncode,r.stdout
done=set()
queue={}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
 while len(done)<len(parents):
  for m in parents:
   if m not in done and m not in queue and all(x in done for x in parents[m]):queue[m]=pool.submit(build,m)
  if not queue:raise RuntimeError("Cycle")
  concurrent.futures.wait(list(queue.values()),return_when=concurrent.futures.FIRST_COMPLETED)
  for m in list(queue):
   if queue[m].done():
    code,s=queue.pop(m).result()
    msg(m,code,round(time.monotonic()-start,1))
    if s:msg(s.rstrip())
    if code not in (0,'cached'):sys.exit(1)
    done.add(m)
msg(len(done),'modules built',round(time.monotonic()-start,1))
if args.replay:
 for m in args.targets:
  exe=bin/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
  msg('Starting fresh replay',m,'--fresh --verbose')
  r=subprocess.run([str(exe),'--fresh','--verbose',m],env=env,cwd=root,stdout=log,stderr=subprocess.STDOUT)
  msg('Checker exit',r.returncode)
  if r.returncode:sys.exit(r.returncode)
  msg('Fresh replay OK',m,round(time.monotonic()-start,1))
