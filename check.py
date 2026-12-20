"""Compile the selection module, inspect declaration axioms and replay the compiled modules."""
import argparse, os, re, subprocess, hashlib, sys, tempfile
from pathlib import Path
srcdir = Path(__file__).resolve().parent
modules = {"CliqueSelection": ["common_mass","large_overlap","survive_clique","pair_count","few_candidates","sign_triangle","scalar_tangent","gap_pos","lag_gap"]}
parser = argparse.ArgumentParser()
parser.add_argument('mathlib',type=Path,help='Pinned Mathlib git checkout with cached imports')
parser.add_argument('--fresh',action='store_true',help='Also replay transitive imports')
args = parser.parse_args()
root = args.mathlib.resolve()
env = dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.34.1')
def run(*cmd,cwd=root):
    p = subprocess.run(cmd,cwd=cwd,env=env,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout.strip()
rev = run('git','rev-parse','HEAD')
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Incorrect Mathlib revision')
print('Mathlib',rev)
version=run('lean','--version')
print(version)
if 'version 4.34.1' not in version: raise SystemExit('Incorrect Lean release')

paths=run('lake','env',sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])').splitlines()[-1].split(os.pathsep)
with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    env['LEAN_PATH']=os.pathsep.join([str(wd)]+[str((root/p).resolve()) for p in paths if p])

    import threading
    mutex=threading.Lock()
    def report(*parts):
        with mutex:
            print(*parts,flush=True)
    def compile_module(name):
        expected=modules[name]
        src=srcdir/(name+'.lean')
        content=src.read_bytes()
        code=content.decode('utf8')
        report(hashlib.sha256(content).hexdigest(),src.name)
        if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',code):
            raise SystemExit('Inspect prohibited token')
        if set(re.findall(r'^theorem (\w+)',code,re.M))!=set(expected):
            raise SystemExit('Theorem list changed')
        (wd/src.name).write_bytes(content)
        out=run('lean','-j4','-DwarningAsError=true','-o',name+'.olean',src.name,cwd=wd)
        report(out)
        namespace=name
        reports=re.findall(r"'"+namespace+r"\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
        if {n for n,_ in reports}!=set(expected) or len(reports)!=len(expected):
            raise SystemExit('Missing declaration report')
        for n,ds in reports:
            if set(map(str.strip,ds.split(',')))-{'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unexpected axioms for '+n)
    def replay_module(name):
        replay=run('leanchecker','-v',*(['--fresh'] if args.fresh else []),name,cwd=wd)
        if 'replaying '+name not in replay: raise SystemExit('Missing replay')
        report('replaying',name)
    from concurrent.futures import ThreadPoolExecutor
    batches = [('CliqueSelection',)]
    if {m for batch in batches for m in batch} != set(modules):
        raise SystemExit('Missing build target')
    with ThreadPoolExecutor(max_workers=3) as compiler, ThreadPoolExecutor(max_workers=2) as checker:
        checks=[]
        for batch in batches:
            list(compiler.map(compile_module,batch))
            checks.extend(checker.submit(replay_module,name) for name in batch)
        for job in checks:
            job.result()
    print('Audit passed.',sum(map(len,modules.values())),'declarations. Fresh imports:',args.fresh)
