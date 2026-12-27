"""Independent reversed shooting check for the third event, using python-flint 0.9.
Run python -B reverse_check.py [path-to-tubes/seeds.txt]. Assertions required.
"""
from flint import arb as A, arb_series as S, arb_mat as Mat, ctx
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("Enable assertions")
ctx.prec=300
ctx.cap=2
pi=A.pi()
ranks=(5,7,11,13,23,25)
path=Path(sys.argv[1] if len(sys.argv)>1 else 'tubes/seeds.txt')
if path.suffix=='.zip':
    import zipfile
    with zipfile.ZipFile(path) as Z:
        seedtext=Z.read('tubes/seeds.txt').decode()
else:
    seedtext=path.read_text()
z=list(map(A,seedtext.splitlines()[2].split()))
assert len(z)==17
def reduced(z):
    m,e,D=z[-3:]
    return z[:4]+[1+D*sum(z[4:4+i]) for i in range(1,4)]+z[8:13]+[pi-D*e,(D*m/(4*pi)).exp()/2,1+D]
def equations(a):
    c,v,R=a[-3:]
    sites=[S([0])]+a[:4]+[S([1])]
    levels=[S([1])]+a[4:7]+[R]
    weights=[S([1])]+[-u for u in a[7:12]]+[sum(a[7:12])-1]
    residuals=[]
    g=[S([0]) for _ in range(4)]
    interior=[S([0]) for _ in range(3)]
    curvature=K=N=P=S([0])
    for i,(t,w) in enumerate(zip([c]+[c*v*n for n in ranks],weights)):
        # y is physical distance from the midpoint, d = (du/dy)/t
        u,d=S([int(i!=0)]),S([int(i==0)])
        values=[]
        energy=[]
        for j,r in enumerate(levels):
            l=sites[j+1]-sites[j]
            h=r.sqrt()
            sn,cs=(t*h*l).sin_cos()
            U,D=u*cs+(d/h)*sn,d*cs-u*h*sn
            energy.append(((r*u*u+d*d)*l-(U*D-u*d)/t)/2) # integral r u^2
            u,d=U,D
            values.append((u,d))
        residuals.append(u)
        b=w/sum(energy)
        for j,(u,d) in enumerate(values[:4]): g[j]+=b*u*u
        for j in range(3):interior[j]+=b*energy[j+1]
        u,d=values[2]
        # x measured from fixed end gives du/dx=-td
        curvature-=2*b*t*u*d
        K-=b*t*t*u*u
        N-=b*t*t*d*d
        P+=2*b*t*t*t*u*d
    return residuals+g+interior+[curvature],(K,N,P)
def evaluate(y):
    cols=[]
    for i in range(15):
        eq,data=equations([S([t,int(i==j)]) for j,t in enumerate(y)])
        assert len(eq)==15
        cols.append([t[1] for t in eq])
    return Mat([[t[0]] for t in eq]),Mat(cols).transpose(),[t[0] for t in data]
def norm(m):return max(sum(abs(x) for x in row).upper() for row in m.tolist())
I=Mat([[int(i==j) for j in range(15)] for i in range(15)])
x=[t.mid() for t in reduced(z)]
F,J,_=evaluate(x)
B=J.inv().mid()
err=norm(B*F)
print('center displacement',err.str(10))
for radius in ('1e-23','1e-41'):
    r=A(radius)
    X=[u+A(0,r) for u in x]
    _,L,(K,N,P)=evaluate(X)
    lip=norm(I-B*L)
    assert lip<A('1e-8') and err+lip*r<r
    print('contraction on',radius,lip.str(10))
    if radius=='1e-23':
        outer=reduced([u.mid()+A(0,A(2)**-86) for u in z])
        assert all(abs(t-u)<r for t,u in zip(outer,x))
        print('image of 17-dimensional original root box contained')
assert 0<X[0]<X[1]<X[2]<X[3]<1
assert 1<X[4]<X[5]<X[6]<X[-1]
assert all(t>0 for t in X[7:12]) and sum(X[7:12])<1
c,v,R=X[-3:]
opt=sum((b-a)*h.sqrt() for a,b,h in zip([A(0)]+X[:4],X[:4]+[A(1)],[A(1)]+X[4:7]+[R]))
T=R.log()/4
assert c>0 and v>0 and abs(c*opt-pi)+T<pi
assert all(abs(c*v*n*opt-n*pi/2)+T<pi for n in ranks)
# Vary R subject to all equations except zero curvature at contact 3.
idx=range(14)
D=Mat([[L[i,j] for j in idx] for i in idx])
dx=-(D.inv()*Mat([[L[i,14]] for i in idx]))
rate=L[14,14]+sum(L[14,i]*dx[i,0] for i in idx)
assert A('.67471')<2*pi*rate<A('.67472')
m=N/K
assert K>0 and P>0 and X[5]<m<X[6]
b=rate*(X[6]-X[5])/(2*K*(X[6]-m)*(m-X[5]))
assert A('.0622263')<b<A('.0622265')
lo=A('1.4311212175251744966839181111379385387187')
assert lo<R<lo+A('1e-40')
for key,value in zip(('R3','v','x* from fixed end','Gxx speed','opening slope'),(R,v,1-X[2],rate,b)):
    print(key,value.str(44))
print('PASS reversed shooting, root identity and transverse opening data only.')
