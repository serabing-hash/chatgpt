from ref import *
import time
def prep(i,o,d):
 ctx.cap=5
 def aux(z):
    D,r,w,t,q,data=temp(2,i,o,d,z)
    a,_,X,Y=data[3];sn,cs=a.sin_cos()
    bd=sn*sn/(sn*sn+r[3]*cs*cs);bpd=2*w[3]*sn*cs/(sn*sn+r[3]*cs*cs)
    K=[x*x-bd*(x*x+y*y) for x,y in zip(X,Y)]
    ps=[(bpd/f*(x*x+y*y)-2*x*y)/(2*k) for f,x,y,k in zip(t,X,Y,K)]
    aa=[(x-p*y)/(x*x+y*y) for x,y,p in zip(X,Y,ps)];bb=[(y+p*x)/(x*x+y*y) for x,y,p in zip(X,Y,ps)]
    beta=[S([A(x)/100]) for x in (74,0,-55,-31,9,2)]
    beta[1]=-dot(K,beta)/K[1]
    tab=[]
    for j in [2,1,3]:
        a,b,x,y=data[j];sig=1 if j==3 else -1
        if j==3:aa,bb=tab[0][4:6]
        else:x,y=data[j+1][2:]
        tab.append((a,b,x,y,aa,bb))
        sc=[(f*sig*(b-a)).sin_cos() for f in t]
        aa,bb=zip(*[(u*c-v*s*w[j],v*c+u*s/w[j]) for (s,c),u,v in zip(sc,aa,bb)])
    z=[(data[j][1].tan()/w[j]).atan() for j in range(4)]
    return D,r,w,t,q,tab,beta,ps,z,K
 def join(a,b):
    if isinstance(a,S):
        assert a.prec>=5 and b.prec>=5
        return a[0]+ball*(sum(abs(a[j]) for j in range(1,4))+abs(b[4]))
    return [join(x,y) for x,y in zip(a,b)]
 return join(aux(Z),aux(ball))
def mat(i=63,o=0,d=1,N=500):
 D,r,w,t,q,tab,beta,ps,z,K=prep(i,o,d)
 assert z[3]-z[0]<A('.56') and D<A('.432') and all(x>A('.002') for x in q) and all(abs(x)<1 for x in beta) and all(abs(x)<A('2.5') for x in ps)
 assert all(2<x<13 for x in t) and all(abs(x)>A('.1') for x in K)
 # At the common anchor D=0. Retain cancellation in the signed sum.
 # L1(d)=-(t^2-1) sin(2d)^2/2, not -(t^2-1) K(d)/2.
 wh=-(2*z[2]).sin()**2*sum(l*(f*f-1)*k/2 for l,f,k in zip(q,t,K))
 assert abs(wh)<A('.12'),(i,o,d,wh)
 assert sum(l*(f*f-1)*k*k/2 for l,f,k in zip(q,t,K))<A('.9')
 assert sum(abs(x) for x in beta)<2 and sum(abs(x)*(y+1)*A('1.432') for x,y in zip(beta,t))<18
 assert dot(q,[f*f for f in t])<18
 co=[Z]*6
 deriv=[Z]*6; val=[Z]*6; norm=[Z]*6
 DD=[];PP=[];QQ=[];BB=[];dxs=[];ns=[]
 for j,(a,b,X,Y,U,V) in zip([2,1,3],tab):
    sig=1 if j==3 else -1
    n=[0,N,N//3,N*4//5][j];ns.append(n)
    dt=(b-a)/n; W=w[j]
    for k in range(n):
        delta=dt*(2*k+1+ball)/2*sig
        tau=(a if sig>0 else b)+delta
        sn,cs=tau.sin_cos()
        E=1/(cs*cs+sn*sn/r[j]); B=E*sn*sn/r[j];bp=2*sn*cs/W*E;C=1-2*B
        dxs.append(dt*E/W)
        P=[];Q=[];diag=Z
        for f,x,y,u,v,l in zip(t,X,Y,U,V,q):
            s,c=(delta*f).sin_cos()
            m=x*c-y*s/W;h=y*c+x*s*W
            aa=u*c-v*s*W;bb=v*c+u*s/W
            p=bb*m-aa*h
            M=(m*m+h*h).intersection(x*x+y*y/r[j]+(1-1/r[j])*h*h)
            m0=A('1.432')
            pmax=abs(p)+A('.0001')
            Dmax=abs(f*(2*m*h/M+2*p*(m*m/M-B))-bp)+A('.003')
            lh=(3*Dmax**2+(f*f-1))/2
            co[len(P)]=co[len(P)].max(l*lh*m0*(f+1))
            P.append(-sig*(2*f*m*h+M*bp))
            L0=2*f*f*(aa*m-bb*h)-2*f*p*bp-2*C+ball*A('.0001')*(2*f*f+2*f)
            fac=1+ball*A('.00002')
            Q.append(l*fac*L0)
            w0=abs(m*m-M*B)
            ld=abs(L0)+A('.216')*((Dmax+1)**2+f*f)
            kp=m0*(f+1)
            val[len(Q)-1]=val[len(Q)-1].max(l*A('1.001')*w0*lh)
            deriv[len(Q)-1]=deriv[len(Q)-1].max(l*A('1.001')*((kp+A('.432')*(Dmax+2)*w0)*lh+w0*(3*Dmax*ld+2*f*f)))
            norm[len(Q)-1]=norm[len(Q)-1].max(A('1.001')*kp*(abs(L0)+A('.432')*lh))
            diag+=fac*l*(f*f-1)*2*((1-B)*m*m+B*h*h)
        DD.append(diag);PP.append(P);QQ.append(Q);BB.append(dot(beta,P))
 assert sum(co)*A('1.001')<1100
 assert sum(deriv)<100000 and sum(val)<500 and dot(norm,q)<1000 and all(x<200000 for x in norm),(sum(deriv),sum(val),dot(norm,q),max(norm))
 assert dot([abs(x) for x in beta],norm)<50000
 return DD,PP,QQ,BB,dxs,sum(ns[:2])
from flint import arb_mat as Matrix
def col(v):return Matrix(len(v),1,v)
eye=Matrix([[int(i==j) for j in range(7)] for i in range(7)])
def down(m):
 y=Matrix([[m[min(i,j),max(i,j)].mid() for j in range(7)] for i in range(7)])
 e=A(2)**(-56)
 assert all(sum(abs(m[i,j]-y[i,j]) for j in range(7))<e for i in range(7))
 return y-eye*e
def cert(i,o,d,N):
 D,P,Q,B,dx,n=mat(i,o,d,N)
 def mr(a):
    lo=np.array([[fl(x,10**5) for x in row] for row in a],dtype=np.int64)
    hi=np.array([[ce(x,10**5) for x in row] for row in a],dtype=np.int64)
    assert abs(lo).max()<10**7 and abs(hi).max()<10**7
    return lo+hi,hi-lo
 a,b=mr(P);c,h=mr(Q);v,e=mr([[z] for z in B])
 T=200000
 err=60*sum(y*int(z)**2 for y,z in zip(dx,e[:,0].tolist()))/T**2
 assert err<A('.2')
 lim=10**12
 for start,stop in [(n,len(D)),(0,n)]:
    sl=slice(start,stop)
    u=abs(a[sl])@h[sl].T+b[sl]@(abs(c[sl])+h[sl]).T
    u=np.tril(u)+np.tril(u,-1).T
    y=np.array([ce(x,10**8) for x in dx[sl]],dtype=np.int64)
    assert min(y)>0 and int(u.max())*sum(y.tolist())<2**63
    charge=u@y
    M=Matrix(7,7);M[6,6]=12 if start==n else prev
    for j in reversed(range(start,stop)):
        cost=D[j]-err-A(int(charge[j-start]))/(T*T*10**8)-1
        assert cost>0 and dx[j]>0
        p=col(a[j].tolist()+[0])/T
        q=col(c[j].tolist()+[int(v[j,0])])/T
        z=p+M*q
        g=low(cost/dx[j])+(q.transpose()*z)[0,0]
        assert g>0,(i,o,d,j,g)
        lim=min(lim,fl(g,1))
        M=down(M-z*z.transpose()/g)
    prev=M[6,6]
 return lim
if __name__=='__main__':
 from multiprocessing import Pool
 with Pool(2) as pool:
    vals=pool.starmap(cert,[(i,o,2,600) for i in range(28,64) for o in range(2)],chunksize=1)
 print("PASS",len(vals),"records. Minimum pivot floor",min(vals))
