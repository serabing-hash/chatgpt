"""Optical first moment and physical length. Requires python-flint 0.9.0."""
from flint import arb as A,ctx
ctx.prec=96
if not __debug__:raise RuntimeError('enable checks')
T=A('0.089614555 +/- 0.000000005')
V=A('0.51228078 +/- 0.00000013')
W=[(4028,9825,1205),(4028,4726,1720),(4028,4396,1535),(5198,8646,3125),
   (5533,7208,145),(7211,8636,335),(8658,9825,1150),(9188,9706,785)]
assert sum(j[2] for j in W)==10000
D=A('0.0043 +/- 0.0008')
C=[(5,A('.2312')),(11,A('.0308'))]
def base(y):
    return y+sum(w*(V*n*(D+2*y)).sin() for n,w in C)
values={j:base(A(2*j+1,1)/20000) for j in range(4028,9825)}
moment=sum(w*((n*V*D).sin()+T.exp()-1-T)/T for n,w in C)
for l,u,p in W:
    z=values[l]
    for j in range(l+1,u):
        if not values[j]<z:z=z.max(values[j])
    moment+=z*p/10000
print('optical mean upper',moment.upper())
assert moment<A('.707')
a=A('.4028');b=A('.9825')
S=b-a-(1-(-2*T).exp())*(b-A('.707'))
length=S/(a+S+(A.pi()-A('.0804')-b)*(-2*T).exp())
print('physical bound',length)
assert length < A('.2')
pi=A.pi()
Rhi=A('1.432');Rlo=A('1.431');D=Rhi-1
optical=1+(1-b*Rhi.sqrt()/pi)*(Rlo.sqrt()-1)
ground=(pi+T)/optical
mixed=(25*pi/2+T)/optical
assert optical>A('1.1228')
assert (Rlo**A('.1535')-1)/D>A('.13')
A0=8*Rhi*Rhi.sqrt()*(ground**3+mixed**3)/1536
B0=4*ground**2*D/48
for m,U,S0,N in [('1','.134','.069',57),('.87','.117','.060',55)]:
    m=A(m)
    C=D*m*A('.2')**3*(A0*A('.2')+B0*m)/2
    print('retained for compression',m,'log coefficient',C,'score coefficient',C*V)
    assert C<A(U) and C*V<A(S0) and A(S0)/N**4<A('6.75e-9')
print('PASS')
