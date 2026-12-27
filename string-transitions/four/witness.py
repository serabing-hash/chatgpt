"""A rational six-layer witness versus the certified best five at one exact contrast."""
from tube import *
from pathlib import Path
ctx.prec=640
pi=ev.pi=a.pi()
Dtest=a('0.43112121752525')
Rtest=1+Dtest
def old(z,rad=0):
    return ev.system([ev.J(t+a(0,rad),d) for t,d in zip(list(z)+[Dtest],I17.tolist())],2)[:2]
def mid(X):
    return [X[i,0].mid() for i in range(X.nrows())]
def refine(z,func,n):
    for _ in range(n):
        F,G=func(z)
        z=mid(arb_mat([[x] for x in z])-G.inv()*F)
    return z
def small(z):
    F,G=old(z)
    return col(F),take(G)
def optimum():
    z0=refine(z[:16],small,5)
    tol=a('1e-120')
    A0,B0=small(z0)
    inv=B0.inv().mid()
    L=ev.norm(ev.eye(16)-inv*take(old(z0,tol)[1]))
    assert L<a('.01') and ev.norm(inv*A0)<tol/2
    assert all(abs(x-y)+tol<a('7e-14') for x,y in zip(z0,z))
    return z0,(Dtest*(z0[-2]+a(0,tol))/(4*pi)).exp()/2
opt,w0=optimum()
print("R exact 1.43112121752525")
print("five optimum",w0.str(82))
# Approximate a plateau split, then solve terminal equations as a proposal only.
ell=a('.0622264')*(Dtest-z[-1])
Pmid=a('1.214988110540')
beta=(Pmid-1-Dtest*sum(opt[4:6]))/(Dtest*opt[6])
def design(x):
    s=x[:4];p=[x[4],opt[5],opt[6]]
    y=s[:2]+[s[2]-(1-beta)*ell,s[2]+beta*ell,s[3]]
    y=[1-t for t in y[::-1]]
    den=[Rtest,1+Dtest*sum(p),Pmid,1+Dtest*sum(p[:2]),1+Dtest*p[0],a(1)]
    return y,den
def shoot(t,y,rho):
    u,d=0,1
    e=[a(0)]+y+[a(1)]
    for i,r in enumerate(rho):
        w=r.sqrt()
        S,C=(t*w*(e[i+1]-e[i])).sin_cos()
        u,d=u*C+(d/w)*S,d*C-u*w*S
    return u,d
def mixed(z):
    jj=[ev.J(u,d) for u,d in zip(z,I17.tolist())]
    y,rho=design(jj)
    c,w=jj[-2:]
    F=[shoot(c,y,rho)[0]]+[shoot(c*w*n,y,rho)[1] for n in J]
    return arb_mat([[t.a] for t in F]),arb_mat([t.d[:7] for t in F])
if __name__=='__main__' and sys.argv[1:]==['--propose']:
    v0=refine(opt[:4]+[opt[4],pi-Dtest*opt[-1],w0.mid()],mixed,4)
    y,rho=design(v0)
    print('trial predicted difference',(v0[-1]-w0).str(30))
    data=[' '.join(t.mid().str(100,radius=False) for t in L) for L in [y,rho,[v0[-2]]]]
    Path(__file__).with_name('six.txt').write_text('\n'.join(data)+'\n')
def verify():
    from fractions import Fraction as Q
    assert Q("1.43112121752518")<Q("1.43112121752525")<Q("1.43112121752527")
    rows=Path(__file__).with_name('six.txt').read_text().splitlines()
    Y,W,U=[list(map(Q,l.split())) for l in rows]
    assert (len(Y),len(W),len(U))==(5,6,1)
    assert all(r<s for r,s in zip([0]+Y,Y+[1]))
    assert W[0]==Q('1.43112121752525') and W[-1]==1 and all(r>s for r,s in zip(W,W[1:]))
    def to(r):return a(r.numerator)/r.denominator
    y=[to(r) for r in Y]
    density=[to(r) for r in W]
    c=to(U[0])
    lo=c-a('1e-86');hi=c+a('1e-86')
    assert 0<lo<hi<2*pi/Rtest.sqrt()
    assert shoot(lo,y,density)[0]>0 and shoot(hi,y,density)[0]<0
    print('third layer length',(y[2]-y[1]).str(30))
    print('ground bracket radius 1e-86 PASS')
    X=[a(0)]+y+[a(1)]
    optical=sum((X[i+1]-X[i])*r.sqrt() for i,r in enumerate(density))
    T=Rtest.log()/4
    def test(n,score,ground):
        t=ground*score*n
        assert abs(t*optical-n*pi/2)+T<pi
        return (-1)**((n-1)//2)*shoot(t,y,density)[1]
    # For high ranks use the uniform phase bound, with strict uniform slack.
    low=w0+a('7.61446e-47');high=w0+a('7.61447e-47')
    cut=next(k for k in range(3,5001,2) if k*(pi/2-hi*optical*low)>T)
    assert cut>25
    for n in range(3,cut,2):
        u=test(n,low,hi)
        assert u>0
        if n in J:
            b=test(n,high,lo)
            print('rank',n,'signed lower/upper tests',u.str(8),b.str(8))
            assert b<0
    print('uniform positive tail from odd rank',cut)
    print('7.61446e-47 < F(six) - B5 < 7.61447e-47 PASS')
if __name__=='__main__':verify()
