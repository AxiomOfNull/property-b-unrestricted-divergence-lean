"""Offline source, import and provenance checks. The Lean audit checks proof dependencies."""
from pathlib import Path
import hashlib, re, argparse, os, json, subprocess
p=argparse.ArgumentParser()
p.add_argument('--consumer')
p.add_argument('--historical')
p.add_argument('--objects')
p.add_argument('--snapshot')
p.add_argument('--write',action='store_true')
args=p.parse_args()
root=Path(__file__).resolve().parents[1]
os.chdir(root)
def check(test,msg):
    if not test: raise RuntimeError(msg)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def files():
    return sorted(f for g in ['*.lean','Asymptotic/*.lean','EXPERIMENTS/*.lean','Barrier/*.lean']
                  for f in Path().glob(g))
src={s.with_suffix('').as_posix().replace('/','.'):s for s in files()}
deps={}
for k,s in src.items():
    t=s.read_text(encoding='utf-8')
    # Lean also accepts nested comments. Mask those and strings before scanning commands.
    words=[]; i=0; depth=0
    while i<len(t):
        if t.startswith('/-',i): depth+=1; i+=2
        elif depth and t.startswith('-/',i): depth-=1; i+=2
        elif depth: i+=1
        elif t.startswith('--',i): i=t.find('\n',i) if '\n' in t[i:] else len(t)
        elif t[i]=='"':
            i+=1
            while i<len(t) and t[i]!='"': i+=2 if t[i]=='\\' else 1
            i+=1; words.append(' ')
        else: words.append(t[i]); i+=1
    code=''.join(words)
    bad=re.findall(r'\b(?:sorry|admit|sorryAx|axiom|axioms|postulate|unsafe|partial|native_decide|extern|implemented_by|run_tac|exact\?|by_elab|ofReduceBool|ofReduceNat|declare_syntax_cat|macro_rules|elab)\b',code)
    # "#print axioms" is an inspection command.
    clean=code.replace('#print axioms','')
    bad=[b for b in bad if b!='axioms' or re.search(r'\baxioms\b',clean)]
    check(not bad,f'{s} flags {bad}')
    check(k=='Audit' or 'run_cmd' not in code,f'unexpected run_cmd {s}')
    check(not re.search(r'\bset_option\b',code),f'unexpected option {s}')
    imp=re.findall(r'^(?:public )?import (?:all )?([\w.]+)',code,re.M)
    for name in imp:
        check(name in src or name.startswith(('Mathlib.','Lean.','Std.','Init.')),f'{s} import {name}')
    deps[k]=[a for a in imp if a in src]
seen=set()
def walk(k,path):
    check(k not in path,'cycle '+k)
    if k in seen:return
    for dep in deps[k]:walk(dep,path+[k])
    seen.add(k)
walk('Validation',[])
check(seen==set(src),'Unreachable modules '+str(set(src)-seen))
print('Validation import closure',len(seen),'files. Source scan passed.')
print('Local import edges',sum(map(len,deps.values())))
if args.write:
    Path('logs').mkdir(exist_ok=True)
    Path('logs/imports.txt').write_text(''.join(k+' <- '+', '.join(v)+'\n' for k,v in deps.items()),encoding='utf-8')
    Path('logs/sources.txt').write_text(''.join(sha(p)+'  '+p.as_posix()+'\n' for p in files()),encoding='utf-8')
if args.objects:
    obj=Path(args.objects)
    for s in files():check((obj/s.with_suffix('.olean')).is_file(),'missing object '+str(s))
    print('Object coverage',len(src))
if args.snapshot:
    snapshot=Path(args.snapshot)
    for s in files():check(sha(s)==sha(snapshot/s),'source drift '+str(s))
    print('Exact Lean source parity with verification snapshot')
if args.consumer:
    consumer=Path(args.consumer)
    libs=consumer/'.lake/packages'
    pkgs=json.loads(Path('lake-manifest.json').read_text())['packages']
    for entry in pkgs:
        d=libs/entry['name']
        rev=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
        check(rev==entry['rev'],'incorrect revision '+str(d))
        print(entry['name'],rev)
bundle=Path('SHA256SUMS')
if bundle.is_file():
    for line in bundle.read_text(encoding='ascii').splitlines():
        wanted,rel=line.split('  ',1)
        check(sha(Path(rel))==wanted,'archive hash mismatch '+rel)
    print('Bundle SHA256SUMS matched.')
