from pathlib import Path as P
import os,subprocess as sp,sys
root=P.cwd()
os.chdir(P(sys.argv[1],'fresh'))
os.environ['LEAN_PATH']=str(P.cwd())+':'+os.environ['LEAN_PATH']
for name,mod,x,y in [
 ('Square','MinMax','sInf (levels ρ 0 (2*c) j) = (T j)^2','sInf (levels ρ 0 (2*c) j) = T j'),
 ('Nodes','MinMax','(n : Nodes c u j)','(n : Nodes c u (j+1))'),
 ('Jacobian','Affine','s*en g (s*c+h) (s*d+h)','s⁻¹*en g (s*c+h) (s*d+h)'),
 ('Mass','Affine','s⁻¹*mass ρ f (s*c+h) (s*d+h)','s*mass ρ f (s*c+h) (s*d+h)'),
 ('Slope','Match','Transfer ρ σ a b c d α⁻¹','Transfer ρ σ a b c d α'),
 ('Endpoint','ReflectStep','IsLeast (levels ρ 0 (2*c) j) (t^2)','IsLeast (levels ρ 0 (2*c) (j+1)) (t^2)'),
 ('Factor','Variational','S ≤ √(1+e/2)*T j := by','S ≤ √(1-e/2)*T j := by')]:
 s=P(mod+'.lean').read_text()
 assert s.count(x)==1,(name,s.count(x))
 t=P('Fault'+name+'.lean')
 t.write_text(s.replace(x,y))
 p=sp.run(['lean',t.name],stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 (root/'logs'/('Fault'+name+'.txt')).write_text(p.stdout)
 assert p.returncode==1 and 'error:' in p.stdout and not any(w in p.stdout for w in ['unknown module','unknown identifier','timeout','unexpected token','failed to open','unknown constant']),p.stdout[:500]
 print(name,x,'->',y,'REJECTED',p.stdout.splitlines()[0][:110],flush=True)
print('7/7 negative controls rejected')
