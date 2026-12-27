"""Arb proof of event roots, derivatives and constrained curvature.
Run contacts.py separately. All positional variables use s=1-x.
"""
from pathlib import Path
from itertools import combinations
from flint import arb as A, arb_mat as Mat, ctx
ctx.prec=256
pi=A.pi()
ranks=[[5,7,9,11,23,25],[5,7,11,13,23,25],[5,7,11,13,23,25]]
special=[2,3,None]

def need(ok,word):
    if not ok:
        raise ArithmeticError(word)

class J:
    """Value with 17 derivatives."""
    def __init__(self,x,d=None):
        self.a=A(x)
        self.d=[A(0)]*17 if d is None else d
    def __add__(self,o):
        if not isinstance(o,J):
            return J(self.a+o,self.d)
        return J(self.a+o.a,[x+y for x,y in zip(self.d,o.d)])
    __radd__=__add__
    def __neg__(self):
        return J(-self.a,[-x for x in self.d])
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        if not isinstance(o,J):
            return J(self.a*o,[x*o for x in self.d])
        return J(self.a*o.a,[x*o.a+self.a*y for x,y in zip(self.d,o.d)])
    __rmul__=__mul__
    def unary(self,x,r):
        return J(x,[r*d for d in self.d])
    def __truediv__(self,o):
        if not isinstance(o,J):
            return self*(A(1)/o)
        return self*o.unary(1/o.a,-1/o.a**2)
    def sqrt(self):
        t=self.a.sqrt()
        return self.unary(t,1/(2*t))
    def exp(self):
        y=self.a.exp()
        return self.unary(y,y)
    def sin_cos(self):
        y,u=self.a.sin_cos()
        return self.unary(y,u),self.unary(u,-y)

def system(z,k):
    s,p,q=z[:4],z[4:8],z[8:14]
    M,eta,D=z[14:]
    c=-D*eta+pi
    v=(D*M/(4*pi)).exp()/2
    ts=[c]+[c*v*n for n in ranks[k]]
    levels=[1+D*sum(p[:i]) for i in range(4,-1,-1)]
    x=[J(0)]+[1-y for y in s[::-1]]+[J(1)]
    W,H,C=[[J(0)]*4 for _ in range(3)]
    K,N,P=J(0),J(0),J(0)
    eq=[]
    for l,t in enumerate(ts):
        u,d=J(0),J(1)
        vals,areas=[],[]
        for i,rho in enumerate(levels):
            L,w=x[i+1]-x[i],rho.sqrt()
            y,b=d/w,t*w
            sn,cs=(b*L).sin_cos()
            areas.append((u*u+y*y)*L/2+(u*u-y*y)*sn*cs/(2*b)+u*y*sn*sn/b)
            u,d=u*cs+y*sn,d*cs-u*w*sn
            vals.append((u,d))
        eq.append((d if l else u)/D)
        fac=(-q[l-1] if l else J(1))/sum(a*r for a,r in zip(areas,levels))
        for j in range(4):
            u,d=vals[3-j]
            W[j]+=sum(areas[:4-j])*fac*(2*pi)
            H[j]-=u*u*fac
            C[j]+=u*d*t*fac*(4*pi)
            if j==2:
                K-=u*u*t*t*fac
                N-=d*d*t*t*fac
                P-=2*u*d*t*t*t*fac
    event=C[2] if special[k] is None else q[special[k]]
    eq+=[a-W[3] for a in W[:3]]+H+[sum(p)-1,sum(q)-1,event]
    # The gradient is differentiated only in design directions for which
    # every positively weighted score is stationary to first order.
    grad=[h*b*(2*pi) for h,b in zip(H,p)]+[y-W[3] for y in W[:3]]
    return Mat([[e.a] for e in eq]),Mat([e.d for e in eq]),grad,(K.a,N.a,P.a,levels[1].a,levels[2].a,v.a)

def eye(n):
    return Mat([[int(i==j) for j in range(n)] for i in range(n)])
def norm(M):
    return max(sum(abs(a) for a in row).upper() for row in M.tolist())
def select(M,rows,cols):
    return Mat([[M[i,j] for j in cols] for i in rows])
def show(tag,y):
    print(tag,y.str(18))


def check(z,k):
    center=[x.mid() for x in z]
    I=eye(17)
    def run(r):
        return system([J(a+A(0,r),d) for a,d in zip(center,I.tolist())],k)
    r=A(2)**-86
    need(all(abs(x-y)+r<A("1e-24") for x,y in zip(center,z)),"outer box")
    F,B,_,_=run(0)
    _,L,grad,data=run(r)
    R=B.inv().mid()
    err,lip=norm(R*F),norm(I-R*L)
    need(lip<A("1e-8") and err<A("1e-46") and err<r/2,"frozen Newton image")
    print("\nEvent",k+1,"ranks",ranks[k])
    print("center error",err.str(6),"derivative norm",lip.str(6))
    zz=[a+A(0,r) for a in center]
    show("R =",1+zz[-1])
    show("score =",data[-1])
    lb=["1.13131756456072","1.26612167393575","1.43112121752516"]
    ub=["1.13131756456074","1.26612167393578","1.43112121752519"]
    need(A(lb[k])<1+zz[-1]<A(ub[k]),"event enclosure")
    if k==2:
        need(abs((1-zz[2])-A("0.727084233391"))<A("1e-12"),"flat site")
    need(all(x>0 for i,x in enumerate(zz) if i-8!=special[k]),"positive entries")
    a=list(range(16))
    dx=-select(L,a,a).inv()*select(L,a,[16])
    speed=L[16,16]+(select(L,[16],a)*dx)[0,0]
    show("six-rank event derivative =",speed)
    need([A("-.11581")<speed<A("-.11579"),A(".04923")<speed<A(".04925"),
          A(".67471")<speed<A(".67472")][k],"event direction")
    if k<2:
        j=special[k]
        rows=[i for i in a if i!=1+j]
        cols=[i for i in a if i!=8+j]
        dw=-select(L,rows,cols).inv()*select(L,rows,[16])
        residual=L[1+j,16]+(select(L,[1+j],cols)*dw)[0,0]
        # M appears in this boundary row only via the test frequency.
        slope=-residual/L[1+j,14]
        show("reduced branch missing-score derivative =",slope)
        need([A(".3545")<slope<A(".3546"),A("-.2704")<slope<A("-.2702")][k],
             "inactive direction")

    # Map seven free coordinates to 17, eliminating p4 and eta (DD row).
    # Hold M, D and q fixed. The first DD derivative fixes dc.
    T=eye(7).tolist()+[[0]*4+[-1]*3]+[[0]*7 for _ in range(9)]
    dc=select(L,[0],range(17))*Mat(T)
    T[15]=[-dc[0,i]/L[0,15] for i in range(7)]
    T=Mat(T)
    A6=select(L,range(1,7),range(17))*T
    jac=Mat([[-A6[i,j]/L[i+1,14] for j in range(7)]+[A(1)] for i in range(6)])
    need((jac*jac.transpose()).det()>0,"augmented gradient rank")
    use=[i for i in range(6) if i!=special[k]]
    d=len(use)-1
    # Omit one positive row by stationarity. Float selects a minor only.
    def minor(j):
        return select(A6,use[:-1],j)
    best=max(combinations(range(7),d),key=lambda j:float(abs(minor(j).det()).mid()))
    rem=[j for j in range(7) if j not in best]
    Y=-minor(best).inv()*select(A6,use[:-1],rem)
    U=Mat([Y.tolist()[best.index(i)] if i in best else
           eye(len(rem)).tolist()[rem.index(i)] for i in range(7)])
    Hess=U.transpose()*Mat([g.d for g in grad])*T*U
    neg=-(Hess+Hess.transpose())*A("0.5")
    print("positive support",len(use),"pivot columns",best)
    for b in range(1,len(rem)+1):
        det=select(neg,range(b),range(b)).det()
        show("minus Hessian leading minor",det)
        lb=[[".762",".455",".000646"],[".438",".192",".000422"],[".175",".000178"]]
        need(det>A(lb[k][b-1]),"second order condition")
    if k==2:
        K,N,P,hi,lo,_=data
        m=N/K
        need(K>0 and P>0 and hi>m and m>lo,"arc geometry")
        width=speed*(hi-lo)/(4*pi*K*(hi-m)*(m-lo))
        for name,value in zip(["K","K_x","rho left","rho arc","rho right","rho_x","width derivative"],
                              (K,P,hi,m,lo,-2*m*P/K,width)):
            show(name,value)
        need(A(".0622263")<width<A(".0622265"),"width estimate")
        need(A("86.5786")<K<A("86.5787") and A("142.1706")<P<A("142.1707"),
             "weighted states")
        need(A("1.31367")<hi<A("1.31369") and A("1.20390")<lo<A("1.20391"),
             "step levels")
        need(A("1.21498")<m<A("1.21500") and A("-3.991")<-2*m*P/K<A("-3.990"),
             "arc and slope")
        curvature=speed/(2*pi)
        opening=2*K*(hi-m)*(m-lo)/(hi-lo)
        gain=curvature**3/(24*K*opening)
        show("cubic log gain coefficient",gain)
        need(A("0.00000034")<gain<A("0.00000036"),"cubic log gain")
if __name__=="__main__":
    seeds=Path(__file__).with_name("seeds.txt").read_text().strip().splitlines()
    need(len(seeds)==3,"input count")
    for k,line in enumerate(seeds):
        z=[A(x) for x in line.split()]
        need(len(z)==17,"input dimension")
        check(z,k)
    print("PASS: local algebra and derivatives. Also run contacts.py. No global claim.")

