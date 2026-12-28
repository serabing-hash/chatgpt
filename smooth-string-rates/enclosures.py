"""Independent DD count on the whole reflected string. No half-angle iterations.
Every smooth profile in the stated construction is between two step strings.
We use physical transfer matrices for these two strings and Sturm comparison.
"""
from flint import arb,ctx
import flint
ctx.prec=1024
def need(cond,where):
    if not cond: raise ArithmeticError(where)
def sign(y):
    if y>0:return 1
    if y<0:return -1
    raise ArithmeticError(("uncertain sign",y))
def pattern(m,j):
    p=m+m%2
    return 2*((j-1)//p)+1+int(m%2 and j%p==0)
def meshes(m,s,remove=False):
    r=(m+1)//2
    q=s**6
    L=s**3/4 if m%2 else s**2/(4*r)
    e=L/8
    # widths in units H=pi/2, before normalizing to [0,1].
    weights=[q**i for i in range(r+int(m%2==0 and not remove))]
    eta=e*weights[-1]**2/2
    lo=[];hi=[]
    for i,w in enumerate(weights):
        a=s**2 if i==r else arb(1)
        length=a/w
        hi.append((length,(w*w+eta).sqrt()))
        if i==len(weights)-1:
            lo.append((length,w))
        else:
            lo.extend([(length*(1-e/2),w),(length*e/2,weights[i+1])])
    return lo+lo[::-1],hi+hi[::-1],L,e
calls=0
def count(mesh,t):
    global calls
    calls+=1
    # X=u', Y=t*u. Both entries are continuous across jumps.
    X=arb(1);Y=arb(0);N=0
    for i,(length,w) in enumerate(mesh):
        v=t*length*w/2
        n=v.floor().unique_fmpz()
        need(n is not None,('ambiguous floor',i,t,v))
        n=int(n)
        sn,cs=(v-n).sin_cos_pi()
        A=cs*X-w*sn*Y
        B=sn*X/w+cs*Y
        sig=sign(B)
        N+=n+int(i>0 and sig!=sign(Y))
        X,Y=(-A,-B) if n%2 else (A,B)
    return N
def main():
    global calls
    print("python-flint",flint.__version__,"precision",ctx.prec)
    tiny=arb(1)/2**140
    cases=brackets=low=0
    largest_bracket=largest_witness=0
    for den in (16,32,64):
        s=arb(1)/den
        for m in [2,3,4,5,6,7,8,9,15,16]:
            start=calls
            cases+=1
            p=m+m%2
            lo,hi,L,e=meshes(m,s)
            # The smooth density lies above lo, below hi.
            d=3*s**3 if m%2 else s**2
            cut=int((1/(4*d)).floor().unique_fmpz())
            ranks={1,m,m+1}
            for k in [0,1,cut-1,cut,cut+1,10**6+13,10**9+7]:
                ranks.update([p*k+1,p*k+m,p*(k+1)])
            for j in sorted(ranks):
                u=pattern(m,j)
                n1=count(hi,(1-7*d)*u+tiny)
                n2=count(lo,(1+7*d)*u-tiny)
                need(n1<j<=n2,('bracket',m,den,j,n1,n2))
                brackets+=1
                largest_bracket=max(largest_bracket,j)
            # t_m > 1-2e, t_j < (1-L/2)(1-2e)U. Proves a true ratio gap.
            j=1 if m%2 else p*(10**9+7)
            nm=count(hi,1-2*e+tiny)
            nj=count(lo,(1-L/2)*(1-2*e)*pattern(m,j)-tiny)
            need(nm<m and nj>=j,('gap',m,den,j,nm,nj))
            low+=1
            largest_witness=max(largest_witness,j)
            print("PASS", "s=1/"+str(den),"m",m,"pairs",len(ranks),"gap rank",j,
                  "N_hi(ref)",nm,"N_lo(gap)",nj,"counts",calls-start)
    print("positive cases",cases,"bracket pairs",brackets,"ratio gaps",low,"matrix counts",calls)
    print("max bracket",largest_bracket,"max witness",largest_witness)
    need((largest_bracket,largest_witness)==(16000000128,16000000112),"rank audit")
    # When m=2 and the short layer is removed, the density is almost constant.
    # Under a supposed 15*s^2 estimate the normalized ratio at j=3 must exceed 0.94.
    s=arb(1)/16
    lo,hi,_,_=meshes(2,s,remove=True)
    n1=count(hi,arb('1.9')); n2=count(lo,arb('3.1'))
    need(n1<2 and n2>=3 and arb('3.1')/(arb('1.9')*3)<1-15*s**2,"control")
    print("Negative control PASS: omitting the short layer breaks the even bound")
if __name__=='__main__':main()
