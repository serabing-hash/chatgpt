from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'certificate'))
from fixed import a,pi,T,v,Y,P,J
import numpy as np
from flint import arb_mat,ctx
ctx.prec=155
ref=[P[0],P[3],P[1]/(P[1]+P[2]),*Y]
I=np.array([[a(int(i==j)) for i in range(7)] for j in range(7)],dtype=object)
def phases(r,ref,T,v):
 x=[b+a(0,a(h)) for b,h in zip(ref,r)]
 p,q,h=x[:3];z=1-p-q
 m=[p,z*h,z*(1-h),q]
 g=[I[0],z*I[2]-h*(I[0]+I[1]),-z*I[2]-(1-h)*(I[0]+I[1]),I[1]]
 S=np.outer(I[2],I[0]+I[1]); S=S+S.T
 R=[S*0,-S,S,S*0]
 def jet(t,s):
  d=a(0);G=I[0]*0;H=S*0
  for i in range(4):
   theta=t*x[3+i]+d
   U=t*I[3+i]+T*G
   u,b=(2*theta).sin_cos()
   l=s*T*m[i]
   w=l.tanh()
   f=(w*u/(1-w*b)).atan()
   d+=f
   B=1/((2*l).cosh()-(2*l).sinh()*b)
   Bp=-2*B**2*(2*l).sinh()*u
   sin,cos=(2*(theta+f)).sin_cos()
   E=s*sin; A=2*s*cos
   H=B*H+(Bp/T)*np.outer(U,U)+A*B*(np.outer(U,g[i])+np.outer(g[i],U))+T*A*E*np.outer(g[i],g[i])+E*R[i]
   G=B*G+(B-1)/T*t*I[3+i]+E*g[i]
  return G/t,H/t
 b,c=jet(a(1),1)
 V=[jet(n*v,-1) for n in J]
 return np.array([b-d for d,e in V]),np.array([c-e for d,e in V])
def point(X):
 return np.array(X.tolist(),float)
def mul(W,H):
 return sum(q*x for q,x in zip(W,H))
def certify(ref,T,v):
 A,H=phases([0]*7,ref,T,v)
 # The stationary event equations give the exact null vector. These rows recover it uniquely.
 N=arb_mat(np.vstack([A.T[[0,1,3,4,5]],np.ones(6,dtype=int).astype(object)]).tolist())
 assert not N.det().contains(0)
 Q=np.array([w[-1] for w in N.inv().tolist()])
 assert all(x>0 for x in Q)
 assert all(x.contains(0) for x in Q@A)
 import scipy.linalg as la
 B=point(A);W=point(mul(Q,H))
 K=la.null_space(B,rcond=1e-10)
 assert K.shape==(7,2)
 L=la.pinv(B.T,rtol=1e-10)@(-.5*W@(np.eye(7)+K@K.T)-.1*np.eye(7))
 scale=a('.000019')
 rad=[n*scale for n in [1,1,6,1,1,1,1]]
 _,Hbox=phases(rad,ref,T,v)
 R=np.array([[a(float(t)) for t in ll] for ll in L])
 w=Q+R@np.array([a(0,h) for h in rad],object)
 assert all(x>0 for x in w)
 M=mul(w,Hbox)+R.T@A+A.T@R
 print('positive multipliers',min(x.lower() for x in w))
 print('lambda',la.eigvalsh(point(M)))
 e,U=la.eigh(point(M))
 U=np.array([[a(float(t)) for t in ll] for ll in U])
 # negative definiteness by interval congruence and verified elimination
 assert not arb_mat(U.tolist()).det().contains(0)
 D=-(U.T@M@U)
 for i in range(7):
  print('pivot lower bound',i,D[i,i].lower().str(15))
  assert D[i,i]>0
  for j in range(i+1,7):
   for k in range(i+1,7):
    D[j,k]=D[j,k]-D[j,i]*D[i,k]/D[i,i]
 print('PASS')
if __name__=='__main__':certify(ref,T,v)
