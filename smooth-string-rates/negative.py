import os,subprocess as sp
from pathlib import Path
root=Path.cwd()
os.chdir('fresh')
os.environ['LEAN_PATH']=str(Path.cwd())+':'+os.environ['LEAN_PATH']
for name,mod,old,new in [
 ('WrongConstant','Three','(𝓝 (4/π))','(𝓝 (3/π))'),
 ('WrongLift','Cross','freq b a q d j ≤ √(1+e/2)*T j','freq b a q d j ≤ √(1-e/2)*T j'),
 ('WrongEven','Together','30 (1/(6*(a+1:ℝ)))','30 (1/(5*(a+1:ℝ)))'),
 ('WrongOdd','Together','90 (1/(4*(a:ℝ)))','90 (1/(4*(a+1:ℝ)))')]:
 src=Path(mod+'.lean').read_text()
 assert src.count(old)==1
 f=Path(name+'.lean')
 f.write_text(src.replace(old,new))
 p=sp.run(['lean',f.name],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 (root/'logs'/(name+'.txt')).write_text(p.stdout)
 assert p.returncode==1 and 'error:' in p.stdout and not any(t in p.stdout for t in ['unknown module','unknown identifier','timeout','unexpected token','failed to open']),p.stdout[:400]
 print(name,'REJECTED',p.stdout.split('error:')[1][:110],flush=True)
print('MUTATIONS PASS')
