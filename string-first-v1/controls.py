"""Negative controls on disposable copies only. Run beside the extracted verification folder, with Python assertions enabled."""
import json,os,sys,tempfile,shutil,subprocess
from pathlib import Path
from hashlib import sha256
from contextlib import ExitStack
from atexit import register
base=Path(__file__).resolve().parent/'verification'
sys.path.insert(0,str(base))
from run import verify_files
verify_files()
ctx=ExitStack()
register(ctx.close)
src=Path(ctx.enter_context(tempfile.TemporaryDirectory()))
shutil.copytree(base/'tubes',src/'tubes')
high=base/'high' 
if not __debug__:raise ValueError("Enable assertions")
os.environ.update(TUBES=str(src/'tubes'),OPENBLAS_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
subprocess.run([sys.executable,'-B','build.py'],cwd=src/'tubes',check=True)
assert sha256((src/'tubes/branch.json').read_bytes()).hexdigest()=='0d710a0e5d119c11f3a10f86a8eb1e0e596c80e6c17af2180ba7ae02813ccb82'
with tempfile.TemporaryDirectory() as d:
    folder=Path(d)/'high'
    shutil.copytree(high,folder)
    os.chdir(folder)
    key=(2,32,0,1,247)
    f=Path('cert/2-32-0-1-247.json')
    data=f.read_bytes()
    def trial(label,cmd,expect=None):
        p=subprocess.run([sys.executable,'-B',*cmd],capture_output=True,text=True)
        if expect is None:assert p.returncode==0 and '354898182462' in p.stdout,(p.stderr,p.stdout)
        else:assert p.returncode!=0 and expect in p.stderr and 'AssertionError' in p.stderr,p.stderr
        print('PASS',label, (p.stdout if not expect else p.stderr).strip().splitlines()[-1],flush=True)
    cmd=['-c','import strict; strict.check('+repr(key)+')']
    trial('unchanged',cmd)
    f.unlink()
    trial('reject missing record',['strict.py'],'set(name(k)')
    f.write_bytes(data)
    for label,j,k,w in [('inconsistent threshold',7,None,15001),('negative dual multiplier',5,(0,0),-1),('excess allocation',5,(0,6),10**13),('invalid Gram square',4,None,None),('zero certificate',2,None,None)]:
        z=json.loads(data)
        if k is not None:z[j][k[0]][k[1]]=w
        elif j==7:z[j]=w
        elif j==4:z[j]=[[10**8]*len(a) for a in z[j]]
        else:
            for a in range(2,7):z[a]=[[0]*len(q) for q in z[a]]
        f.write_text(json.dumps(z))
        target={2:'assert mn>0',4:'assert mn>0',7:'h0==15000',5:'sum(line[6:])' if w>0 else 'len(mu)==6'}[j] if w is not None else 'assert mn>0'
        trial('reject '+label,cmd,target)
    f.write_bytes(data)
    trial('restored',cmd)
    os.chdir(base.parent)
print('PASS six negative controls and restored comparison')
