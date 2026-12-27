if not __debug__: raise ArithmeticError("Enable assertions")
from flint import arb as A,ctx
ctx.prec=170
T=A('1.431121215').log()/4
pi=A.pi()
a=pi/2
examples=[
(5,'.68826687 .76836103 .85418654 .96093271 .97782156','.21687951 .12709419 .27823511 .09270925'),
(7,'.52145354 .67518868','.23167116'),
(11,'.47915082 .84661541 .91862085','.54759944 .17369337'),
(13,'.413166103691249 .735057419410061 .930828987701413','.382558715291320 .385033205269884'),
(23,'.422410227620692 .726975795 .955689084844751','.377845385842400 .387234583578807'),
(25,'.416567950902504 .71255063 .936098494629301','.367514647779225 .367969958572164')]
for n,y,p in examples:
    y=list(map(A,y.split()));p=list(map(A,p.split()));p.append(1-sum(p))
    assert y[0]>0 and all(a0<b0 for a0,b0 in zip(y,y[1:])) and all(x>0 for x in p)
    def shift(t,sign):
        d=A(0)
        for s,m in zip(y,p):
            h=sign*(T*m).tanh()
            u,w=(2*(t*s+d)).sin_cos()
            d+=(h*u/(1-h*w)).atan()
        return d
    L=pi-shift(1,1)
    v=A({5:'.5134685', 7:'.5133226',11:'.5125193',13:'.51228209',23:'.51228168',25:'.51228155'}[n])
    assert L>y[-1] and 129*(a-v*L)>T
    assert v>A('.51228091')
    floor_score=A(".51228065")
    assert n*(a-floor_score*L)-shift(n*floor_score,-1)<0
    slacks=[]
    for j in range(3,129,2):
        delta=j*(a-v*L)-shift(j*v,-1)
        assert delta<0 if j==n else delta>0
        if j!=n: slacks.append(delta)
    print('omitted',n,'score above',v.str(12),'smallest retained phase slack',min(slacks).str(12))
print('Witness checks passed')
