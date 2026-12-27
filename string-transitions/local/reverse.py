"""Independent nonrigorous diagnostic.
Shoot angles from the midpoint. Find every frequency separately, with
no eigenfunction integrals or forward derivative formulas. Reconstruct
gradients and tangent Hessians by symmetric finite differences.
"""
from pathlib import Path
from mpmath import mp
mp.dps=75
a=mp.pi/2
expected=[[".7626710326643621",".4557678013456859",".000646876402491"],
          [".438486404044377",".19273112726166",".00042213938238"],
          [".1750634331712343",".0001783226462647"]]

def verify(i,line):
    r=[5,7,9,11,23,25] if i==0 else [5,7,11,13,23,25]
    z=list(map(mp.mpf,line.split()))
    y=mp.matrix(z[:7])
    q=mp.matrix(z[8:14])
    M,e,D=z[-3:]
    v=mp.exp(M*D/(4*mp.pi))/2
    c=mp.pi-e*D
    def scores(design):
        s=[mp.zero]+list(design[:4])+[mp.one]
        p=list(design[4:7])
        w=[mp.sqrt(1+D*sum(p[:j])) for j in range(4)]+[mp.sqrt(1+D)]
        tau=[(b-a)*W for a,b,W in zip(s,s[1:],w)]
        def shoot(n,t0):
            def B(t):
                angle=t*tau[0]
                for j in range(4):
                    b=w[j+1]/w[j]
                    if n!=2:
                        b=1/b
                    u,d=mp.sin(angle),mp.cos(angle)
                    angle+=mp.atan((b-1)*u*d/(d*d+b*u*u))+t*tau[j+1]
                return angle-n*a
            return mp.findroot(B,(t0,t0+mp.mpf("1e-7")))
        C=shoot(2,c)
        return mp.matrix([4*mp.pi/D*mp.log(2*shoot(n,c*n*v)/(n*C)) for n in r])
    center=scores(y)
    if max(abs(u-M) for u in center)>mp.mpf("1e-40"):
        raise ArithmeticError("angle or mode mismatch")
    h=mp.mpf("1e-15")
    G=mp.matrix(6,7)
    for j in range(7):
        step=mp.eye(7)[:,j]*h
        G[:,j]=(scores(y+step)-scores(y-step))/(2*h)
    if max(abs(u) for u in G.T*q)>mp.mpf("1e-21"):
        raise ArithmeticError("weighted gradient")
    positive=[j for j in range(6) if abs(q[j])>mp.mpf("1e-30")]
    A=mp.matrix([[G[j,k] for k in range(7)] for j in positive[:-1]])
    m=A.rows
    W=mp.matrix(7,7-m)
    W[:m,:]=-(A[:,:m]**-1)*A[:,m:]
    W[m:,:]=mp.eye(7-m)
    def curvature(d):
        s=h*d
        return -mp.fdot(q,scores(y+s)+scores(y-s)-2*center)/h**2
    H=mp.matrix(7-m,7-m)
    for j in range(7-m):
        H[j,j]=curvature(W[:,j])
        for k in range(j):
            H[j,k]=H[k,j]=(curvature(W[:,j]+W[:,k])-H[j,j]-H[k,k])/2
    minors=[mp.det(H[:j,:j]) for j in range(1,8-m)]
    print("event",i+1,"negative Hessian minors",*[mp.nstr(t,17) for t in minors])
    for b,t in zip(expected[i],minors,strict=True):
        if abs(mp.mpf(b)-t)>mp.mpf("1e-14"):
            raise ArithmeticError("minor mismatch")
rows=Path(__file__).with_name("seeds.txt").read_text().strip().splitlines()
if len(rows)!=3:
    raise ArithmeticError("seed count")
for i,line in enumerate(rows):
    verify(i,line)
print("PASS numerical cross-check. No interval or global assertion.")

