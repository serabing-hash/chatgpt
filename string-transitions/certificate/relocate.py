"""Uniform optical relocation inequalities with full-rank angular margins."""
from fixed import a,pi,T,v,J,Y
T=a(".089614555")+a(0,a("5e-9"))  # full contrast window, anchors fixed at the R3 sites
if not __debug__:raise RuntimeError('Do not disable assertions')
# Source endpoints in hundredths, four proportions in thousandths, output lower bound in thousandths.
zones=[
  (0,0,(382,146,243,229),640),
  (0,10,(393,323,0,284),235),
  (0,15,(473,252,0,275),90),
  (0,17,(519,212,0,269),45),
  (0,18,(545,190,0,265),25),
  (0,19,(572,167,0,261),7),
  (128,324,(344,494,0,162),15),
  (129,324,(372,508,0,120),37),
  (130,324,(402,519,0,79),60),
  (136,324,(615,385,0,0),155),
  (144,324,(753,0,247,0),185),
  (160,324,(346,333,321,0),280)]
def verify():
    cap=a('0.512283')
    assert v<cap and pi+T<a('3.24') and pi-T>a('1.61')
    v0=a('0.51228065')
    assert v0<v
    u=(v0+cap)/2+a(0,(cap-v0)/2)
    # Integral twice the Taylor remainder for one unsigned phase derivative.
    def third(s):
        B=(2*T*s).exp()
        return T*T*(B+3*B**2+2*B**3)
    L=256
    M=sum(a(2*(L-k)+1)/(L*L)*third(a(k)/L) for k in range(1,L+1))
    print('Remainder constant',M.str(12))
    assert M<a('.05523')
    coords=[a(j)/100 for j in range(325)]
    dest=Y+[a('.55')]
    tables=zones+[(0,10,(0,0,0,0,1000),55),(131,324,(0,0,0,0,1000),10)]
    worst=[a(10)]*len(tables)
    for n in J:
        t=n*u
        def tr(x):return (2*x).sin_cos()+(2*t*x).sin_cos()
        def base(r):return r[0]+r[2]/t
        def kern(r,z):return 2*T*(r[0]*z[1]-r[2]*z[3]/t)
        tri=[tr(x) for x in coords]
        h=[tr(x) for x in dest]
        b=[base(r) for r in tri]
        q=[base(r) for r in h]
        for k,(x,r) in enumerate(zip(coords,tri)):
            assert all(x<X or X<x for X in Y) and (k==55 or x<dest[4] or x>dest[4])
            G=[w+(kern(R,r) if X<x else kern(r,R)) for X,w,R in zip(dest,q,h)]
            H=[(w+(kern(s,r) if i<=k else kern(r,s))).upper() for i,(s,w) in enumerate(zip(tri,b))]
            for i,(lo,hi,row,target) in enumerate(tables):
                assert min(row)>=0 and sum(row)==1000
                I=(4*(1+t)*(4*T+(1+2*T if hi else 0)))/(8*10000)
                err=I+M*(1+1/t)*(1 if hi else a(1)/2)
                out=sum(g*w for g,w in zip(G,row))/1000
                val=out-max(H[lo:hi+1])-err
                worst[i]=min(worst[i],val.lower())
                assert val>a(target)/1000,(n,k,lo,hi,row,target,val)
    for r,m in zip(tables,worst):print(*r,m.str(10))
    c=v0*T/((pi+T)*(2*T).exp())
    assert c>a('.01187')
    print('Feasible deficit multiplier',c.str(12))
    print('PASS')
if __name__=='__main__':verify()
