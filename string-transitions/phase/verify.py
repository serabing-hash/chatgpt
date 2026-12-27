"""Riccati quadratic certificate. Run with python-flint 0.9.0"""
from flint import arb as a,arb_mat as mat,arb_poly as poly,ctx
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
ctx.prec=146
z=[a(s)+a(0,a('1e-24')) for s in (Path(__file__).resolve().parent/'seeds.txt').read_text().splitlines()[-1].split()]
D=z[-1]; R=1+D; w=R.sqrt()
c=a.pi()-D*z[-2]; v=(D*z[-3]/(4*a.pi())).exp()/2
t=[a(1)]+[v*n for n in [5,7,11,13,23,25]]
X=[a(0)]+[x*c for x in z[:4]]+[c]
r=[1+D*sum(z[4:4+j]) for j in range(5)]
J=range(7)
T=[b*b for b in t]
q=[-a(1)]+z[8:14]
def dot(x,y):return sum(b*f for b,f in zip(x,y))
def basis(x,j):
    U=[a(0)]*7;V=[a(1)]*7;W=[1/w]*7;Y=[a(0)]*7
    for k in range(4,j-1,-1):
        d=((x if j==k else X[k])-X[k+1]); f=r[k].sqrt()
        for i in J:
            sn,cs=(t[i]*f*d).sin_cos()
            U[i],V[i]=cs*U[i]+sn*V[i]/f,cs*V[i]-sn*U[i]*f
            W[i],Y[i]=cs*W[i]+sn*Y[i]/f,cs*Y[i]-sn*W[i]*f
    return U,V,W,Y
norm=[a(0)]*7
for j in range(5):
    u,d,_,_=basis(X[j+1],j)
    norm=[norm[i]+(X[j+1]-X[j])*(d[i]*d[i]+r[j]*u[i]*u[i]) for i in J]
g=[q[i]*norm[0]/norm[i] for i in J]
def coeff(x,j):
    u,d,b,y=basis(x,j)
    A=[s*s for s in u]
    B=[2*w*t[i]*u[i]*b[i] for i in J]
    a1=[2*t[i]*u[i]*d[i] for i in J]
    a2=[2*T[i]*(d[i]*d[i]-r[j]*A[i]) for i in J]
    b1=[2*T[i]*w*(d[i]*b[i]+u[i]*y[i]) for i in J]
    b2=[4*T[i]*t[i]*w*(d[i]*y[i]-r[j]*u[i]*b[i]) for i in J]
    return A,B,a1,a2,b1,b2
def col(y):return mat(7,1,y)
I=mat([[int(i==j) for j in J] for i in J])
def outer(x,y):return x*y.transpose()
def down(P):
    # Symmetric dyadic matrix weakly below the enclosed symmetric target.
    Q0=mat([[P[min(i,j),max(i,j)].mid() for j in J] for i in J])
    Q=Q0-(a(2)**(-40))*I
    assert all(sum(abs((P-Q0)[i,j]) for j in J)<a(2)**(-40) for i in J)
    return Q
def jump(P,e2):
    u,b,*_=coeff(X[4],4)
    C=col(u)
    V=col([g[i]*b[i] for i in J])+2*P*C
    k=(C.transpose()*P*C)[0,0]+sum(g[i]*u[i]*b[i] for i in J)/2-e2
    print('jump k',k.str(10))
    assert k>0
    return down(P-outer(V,V)*(1/(4*k)))
def ric(P,x,j,h,N,z2):
    A,B,a1,a2,b1,b2=coeff(x,j)
    C=[col([-s for s in a1]),col([-h*s for s in a2])]
    D=[col([-g[i]*b1[i] for i in J]),col([-h*g[i]*b2[i] for i in J])]
    f=[-4*h**2*r[j]*s for s in T]
    for n in range(2,N+1):
        for Z in (C,D):
            Z.append(col([f[i]*Z[-2][i,0]/(n*(n-1)) for i in J]))
    # Last coefficient is Taylor remainder of a sine or cosine.
    for Z in (C,D):
        Z[-1]=col([a(0,abs(Z[-1][i,0])+abs(Z[-2][i,0])*2*h*r[j].sqrt()*t[i]/N) for i in J])
    k=[dot([g[i]*T[i] for i in J],A)+[75,0,0,0,45][j]-z2]
    for n in range(1,N+1):
        k.append(-h*sum(g[i]*T[i]*C[n-1][i,0] for i in J)/n)
    # Taylor remainder for K requires the order N-1 derivative of C.
    k[-1]=a(0,abs(k[-1])+h*sum(abs(g[i])*T[i]*(abs(C[-2][i,0])+abs(C[-3][i,0])*2*h*r[j].sqrt()*t[i]/(N-1)) for i in J)/N)
    low=k[0]-sum(abs(x) for x in k[1:])
    assert low>1,(j,x,k,low)
    eps=a('1e-6')
    # Match 4k(P' - eps I) = (D+2PC)(D+2PC)^T through order N-1.
    pp=[P]; U=[]
    for n in range(N):
        u=D[n]
        for i in range(n+1):u+=2*pp[i]*C[n-i]
        U.append(u)
        rhs=I*(eps*k[n]*h)
        for i in range(n+1):
            rhs+=outer(U[i],U[n-i])*(h/4)
            if i:rhs-=pp[n+1-i]*(k[i]*(n+1-i))
        pp.append(rhs*(1/(k[0]*(n+1))))
    # Coefficients n < N vanish identically by the recurrence.
    to_poly=lambda Z,i,j=0:poly([p[i,j] for p in Z])
    p=[[to_poly(pp,i,jj) for jj in J] for i in J]
    u=[to_poly(D,i)+sum(2*p[i][jj]*to_poly(C,jj) for jj in J) for i in J]
    err=a(0)
    k4=poly(k)*4
    for i in J:
        for jj in range(i+1):
            G=k4*(p[i][jj].derivative()*(1/h)-poly([eps*int(i==jj)]))-u[i]*u[jj]
            err=max(err,sum((abs(co) for co in G.coeffs()[N:]),a(0)).upper())
    assert 7*err<4*eps*low,(j,x,h,err)
    assert err<a('1e-6')
    return down(mat([[p[i][jj](-1) for jj in J] for i in J])),err
def prove(pen,e2,z2):
    pen=list(map(a,pen));e2=a(e2);z2=a(z2)
    P=I*0
    for k,penalty in enumerate(pen,2):
        C=col([a(int(i==k)-int(i==1)) for i in J])
        P+=outer(C,C)*penalty
    P=down(P)
    print('penalties',*(s.str(3) for s in pen),'e2',e2.str(3),'z2',z2.str(3))
    for j in range(4,-1,-1):
        left=X[j] if j>0 else a('.358')
        right=X[j+1] if j<4 else a('.973')
        n=[100,520,60,165,65][j]
        h=(right-left)/n
        err=a(0)
        for m in range(n):
            P,E=ric(P,right-h*m,j,h,14,z2)
            err=max(err,E)
        print('plateau',j,'tail',err.str(7),'max norm',max(abs(s).upper() for s in P.entries()).str(7),flush=True)
        if j==4:P=jump(P,e2)
if __name__=='__main__':
    prove([12,12,3,1,0],'.03','.37')
