"""Reproduce the interval inequalities and the seven-dimensional cover offline."""
from pathlib import Path
import hashlib,os,shutil,subprocess as sp,sys,tempfile
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
    raise RuntimeError("Assertions must be enabled")
if sys.argv[1:] not in ([],["--quick"]): raise SystemExit("python -B replay.py [--quick]")
env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
env['PATH']=str(Path(sys.executable).parent)+os.pathsep+env['PATH']
def check():
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,name=line.split(maxsplit=1)
        assert (root/name).resolve().is_relative_to(root)
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==h,name
    for path in ['certificate','phase']:
        assert (root/path/'seeds.txt').read_bytes()==(root/'local/seeds.txt').read_bytes()
    for f in (root/'beyond').glob('control_*.txt'):
        assert f.read_bytes()==(root/'ranks'/f.name).read_bytes()
    print('PASS manifest and shared inputs',flush=True)
def run(task):
    sub,names=task
    path=work/sub
    for name in names.split():
        if name=='cover':
            flags=['g++','-O3','-std=c++17','-ffp-contract=off','-fno-fast-math']
            for exe in ['cover','verify']:
                sp.run(flags+[exe+'.cpp','-o',exe],cwd=path,env=env,check=True)
            with (work/'tree').open('wb') as f:
                sp.run(['./cover','0','128'],cwd=path,stdout=f,stderr=sp.DEVNULL,env=env,check=True)
            with (work/'tree').open('rb') as f:
                output=sp.check_output(['./verify'],cwd=path,stdin=f,env=env).decode()
            print(output.splitlines()[-1],flush=True)
            assert 'PASS ' in output
        else:
            cmd=['sh','run.sh'] if name=='run' else [sys.executable,'-B',name+'.py']
            output=sp.check_output(cmd,cwd=path,env=env).decode()
            if sub in ['windows','beyond','ranks']:
                assert output.splitlines().count('PASS')==dict(windows=7,beyond=18,ranks=23)[sub]
            if sub=='local' and name=='events': print(output,flush=True)
        print('PASS',sub,name,flush=True)
if __name__=='__main__':
    check()
    jobs=[('local','events contacts reverse'),('certificate','events fixed relocate central'),
          ('four','constants tube witness'),('phase','verify gap nonlinear obstruction'),
          ('support','isolate terminal length'),('.','bridge constants separation_check'),
          ('active','verify endpoints slope')]
    if len(sys.argv)==1:
        jobs=[('four','cover'),('transfer','verify'),('gap','verify_gap consequences')]+[(d,'run') for d in 'upper ranks dmin dmax cap beyond windows'.split()]+jobs
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)/'proof'
        shutil.copytree(root,work,ignore=shutil.ignore_patterns('.git','__pycache__','*.so'))
        with ThreadPoolExecutor(3) as pool:list(pool.map(run,jobs))
    print('PASS', 'quick subset' if len(sys.argv)>1 else 'complete replay', '— unrestricted equality remains open.')
