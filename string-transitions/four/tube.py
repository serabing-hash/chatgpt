from local import *
import events as ev
if not __debug__:raise RuntimeError("Do not disable assertions")
ctx.prec=225
z=[a(x).mid() for x in (ev.Path(ev.__file__).with_name('seeds.txt')).read_text().splitlines()[2].split()]
I17=ev.eye(17)
def block(r,d):
    return ev.system([ev.J(b+a(0,r if i<16 else d),w) for i,(b,w) in enumerate(zip(z,I17.tolist()))],2)
j=list(range(16))
take=lambda A:ev.select(A,j,j)
col=lambda A:ev.select(A,j,[0])
def tube(tol):
 width=tol+a('1e-23')
 r=tol*a(".7")
 mat=take(block(0,0)[1]).inv().mid()
 F=col(block(0,0)[0]); _,D,_,_=block(r,width)
 dv=ev.select(D,j,[16])
 lip=ev.norm(ev.eye(16)-mat*take(D))
 err=ev.norm(mat*F)+ev.norm(mat*dv)*width
 print('radius',r.str(5),'contraction',lip.str(10),'defect/r',(err/r).str(12))
 assert lip<a('.5') and err<r*(1-lip)
 dc=-(mat*ev.select(block(0,0)[1],j,[16])).mid()
 errdc=ev.norm(mat*(take(D)*dc+dv))/(1-lip)
 deriv=arb_mat([[dc[i,0]+a(0,errdc)] for i in j])
 speed=D[16,16]+(ev.select(D,[16],j)*deriv)[0,0]
 print('curvature scaled slope',speed)
 assert speed>a('.66')
 S=[u+a(0,r) for u in z[:16]]+[z[-1]+a(0,width)]
 D=S[-1];c=pi-D*S[-2];v1=(D*S[-3]/(4*pi)).exp()/2
 T1=(1+D).log()/4
 wprime=v1*(S[-3]+D*deriv[14,0])/(4*pi)
 print("step score derivative",wprime.str(12))
 assert 0<wprime<a(".025")
 assert all(u>0 for u in S) and v1>a('.51228065') and v1<a('.51228091')
 L=[a(0)]+S[:4];W=[(1+D*sum(S[4:4+i])).sqrt() for i in range(5)]
 Z=[c*sum((L[k+1]-L[k])*W[k] for k in range(i+1)) for i in range(4)]
 P1=[(W[i+1]/W[i]).log()/(2*T1) for i in range(4)]
 X=[P1[0],P1[3],P1[1]/(P1[1]+P1[2]),*Z]
 print('tube shift',max(abs(i-k).upper() for i,k in zip(X,ref)).str(6))
 assert all(abs(i-k)<a('1e-8') for i,k in zip(X,ref))
 assert all(0<x<y<1 for x,y in zip(L[1:],L[2:]))
 assert 0<c<2*pi/W[4]
 Lopt=Z[-1]+c*W[4]*(1-L[-1])
 assert all(abs(n*v1*Lopt-n*pi/2)+T1<pi for n in J)
 print('v interval',v1.str(16))
 return X,v1,T1
if __name__=="__main__":
 X,w,t=tube(a("1e-13"))
 certify(X,t,w)
