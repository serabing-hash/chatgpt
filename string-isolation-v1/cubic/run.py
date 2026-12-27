"""Independent, offline replay of the cubic certificate. Keep assertions enabled."""
from pathlib import Path
import os, shutil, sys, tempfile, subprocess
if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
    raise RuntimeError('Python assertions must be enabled')
root=Path(__file__).resolve().parent
def run(folder,*args):
    print('Checking',*args,flush=True)
    subprocess.run([sys.executable,'-B',*args],cwd=folder,check=True)
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        tubes=Path(work)/'tubes'
        shutil.copytree(root/'tubes',tubes)
        os.environ.update(TUBES=str(tubes),OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
        run(tubes,'build.py')
        run(tubes,'verify.py','3')
        run(root,'reverse_check.py',str(tubes/'seeds.txt'))
        for name in ('rank.py','scalars.py','extcost.py','nonlinear.py'):
            run(root/'local',name)
        print('PASS all cubic isolation certificates. No global comparison is asserted.')
