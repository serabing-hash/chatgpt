"""Numerical stationary events. Output digits are not an interval certificate.
Run python precise.py with mpmath installed. No other dependencies.
"""
from mpmath import mp
mp.dps=72
pi=mp.pi
seeds=[
('5 7 9 11 23 25',10,'''0.14347371076257767 .22274640241215279 .2450138815191048 .33462588049064046 .30871082342714234 .29127344254208698 .11488142677811061 .28513430725265998 .28963714909822919 .49671339910395684 0 .19774344374225197 .008049474205217276 .007856533850344764 .79469606349848987 1.3127546843601832 .13131756456071042'''),
('5 7 11 13 23 25',11,'''1.4809074454465768e-01 2.4336511176389422e-01 2.7022189927837620e-01
 3.3086631065220296e-01 3.4058204497455613e-01 2.4791150415296734e-01
 1.6635922992874178e-01 2.4514722094373476e-01 2.6933696876330193e-01
 5.2144979567141803e-01 1.9655722849374696e-01 0
 9.3433158384199338e-03 3.3126912331131789e-03 7.5199372696347311e-01
 1.2113229779959998e+00 2.6612167393580571e-01'''),
('5 7 11 13 23 25',-1,'''0.15772545345037248 0.24840771277069132 0.27291576660946637
 0.33651674545657484 0.3289816469957389  0.14397713247704913
 0.2546297519105155  0.2724114686166965  0.2508423110479892
 0.5406835361887304  0.19083932164645043 0.00684273431380144
 0.00530647729062005 0.00548561951240835 0.7072650705610191
 1.100480747424739 0.43112121752962185''')]
def residual(z,A,j,report=False):
 z=list(z)
 s,p,q,M,e,D=z[:4],z[4:8],z[8:-3],z[-3],z[-2],z[-1]
 c=pi-D*e
 V=mp.exp(D*M/(4*pi))/2
 t=[c]+[n*c*V for n in A]
 rho=[1+D*sum(p[:i]) for i in range(4,-1,-1)]
 ends=[mp.zero]+[1-x for x in s[::-1]]+[mp.one]
 W,H,J=[mp.zero]*4,[mp.zero]*4,[mp.zero]*4
 eq=[]
 alpha=beta=bp=0
 for l,(T,Q) in enumerate(zip(t,[mp.one]+[-a for a in q])):
  u,d=mp.zero,mp.one
  ints=[]; vals=[]
  for i,r in enumerate(rho):
   w=mp.sqrt(r); L=ends[i+1]-ends[i]; k=w*T
   a,b=mp.cos(k*L),mp.sin(k*L); v=d/w
   ints.append((u*u+v*v)*L/2+(u*u-v*v)*a*b/(2*k)+u*v*b*b/k)
   u,d=u*a+v*b,d*a-u*w*b
   vals.append((u,d))
  fac=Q/mp.fdot(ints,rho)
  eq.append((d if l else u)/D)
  for i in range(4):
   u,d=vals[3-i]
   W[i]+=2*pi*sum(ints[:4-i])*fac
   H[i]-=u*u*fac
   J[i]+=4*pi*u*d*T*fac
   if i==2:
    alpha-=d*d*T**2*fac
    beta-=u*u*T**2*fac
    bp-=2*u*d*T**3*fac
 if report:
  for name,a in zip(('V','c','alpha','beta','Dprime','rhoarc','rhoprime','W3minus','W3plus'),(V,c,alpha,beta,bp,alpha/beta,-2*alpha*bp/beta**2,4*pi*(alpha-rho[2]*beta),4*pi*(alpha-rho[1]*beta))):
   print(name,mp.nstr(a,46))
  print('W2',*[mp.nstr(a,19) for a in J])
 return mp.matrix(eq+[v-W[3] for v in W[:3]]+H+[sum(p)-1,sum(q)-1,z[j] if j>=0 else J[2]])
def solve(A,j,initial):
 f=lambda x:residual(x,A,j)
 z=mp.matrix(initial)
 for _ in range(5):
  y=f(z)
  n=len(z); J=mp.matrix(n,n); h=mp.mpf('1e-26')
  for k in range(n):
   a,b=z.copy(),z.copy()
   a[k]+=h;b[k]-=h
   J[:,k]=(f(a)-f(b))/(2*h)
  if max(map(abs,y))<mp.mpf('1e-57'):break
  z-=mp.lu_solve(J,y)
 print('ranks',*A,'event index',j)
 print('max residual',mp.nstr(max(map(abs,f(z))),6))
 print('s[4] p[4] q[6] M eta D')
 print(*[mp.nstr(a,49) for a in z],sep='\n')
 dr=mp.lu_solve(J[:n-1,:n-1],-J[:n-1,n-1])
 print('event derivative',mp.nstr((J[n-1:,:n-1]*dr)[0]+J[n-1,n-1],30))
 residual(z,A,j,True)
 return z
if __name__=='__main__':
 for ranks,j,s in seeds:
  solve(list(map(int,ranks.split())),j,list(map(mp.mpf,s.split())))
