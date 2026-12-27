"""Check the numerical interfaces between the independent proofs."""
from decimal import Decimal as D
from pathlib import Path
from sys import path
root=Path(__file__).resolve().parent
path.insert(0,str(root/'certificate'))
from fixed import pi,v,a,Y,R
from relocate import T
from flint import ctx
if not __debug__:raise RuntimeError("Enable assertions")
assert ctx.prec>=122
seed=(root/'certificate/seeds.txt').read_text().splitlines()[2].split()
for d in ('phase','local'):
    assert seed==(root/d/'seeds.txt').read_text().splitlines()[2].split()
u=a('.51228091')
v0=a('.51228065')
target=a('.512281')
assert v0<v<u<target
assert a('1.431121215')<R<(4*a('.08961456')).exp()
assert T.contains(a('1.431121215').log()/4) and T.contains(a('.08961456'))
assert u-v<a('0.000000259388')
assert 9*(u-v)<a('.512283')-v
print('C =',v.str(22),'u-C =',(u-v).str(15))
assert pi-T-a('1.44')>pi/2
gamma=v0*T/((pi+T)*(2*T).exp())
assert gamma>a('.01187')
b=(u-v0)/(a('.01187')*a('.185'))
assert b<a('.000119')
e=2*T*(2*T).exp()*a('.000119')
assert e<a('.0000256')
print('budget upper',b.str(14),'phase error upper',e.str(14))
assert 51*a('.512288')*(a('.07884')-pi+pi/(2*a('.512288')))>T
for n,w in [(3,'.512290'),(9,'.512288')]:
    slack=(a(w)-target)*(pi-T)*(-2*T).exp()-e*(target+a(1)/n)
    print('omitted slack per rank',n,slack.str(14))
    assert slack>a('1.3e-6')
assert 1-T/T.sinh()+b<a('.0015')
print('window loss upper',(1-T/T.sinh()+b).str(14))
wins={}
for line in (root/'windows/windows.txt').read_text().splitlines():
    key,l,r,p,depth=line.split()
    l,r,p=map(D,[l,r,p])
    k=D((root/'windows'/(key+'.num')).read_text().strip())
    assert D(0)<k<D('.01')
    wins[key]=((l-D('.0804'))/2,(r-D('.07884'))/2,p-D('.0015'))
    print(key,*(str(i) for i in wins[key]))
assert list(wins)==['m1','p2','p3','m4','p5','p1','p4']
for row in [['m1','p2','p3','m4'],['m1','p5','m4']]:
    for x,y in zip(row,row[1:]):
        assert wins[x][1]<wins[y][0]
assert sum(wins[i][2] for i in ('m1','p5','m4'))==D('.8795')
for i,key in enumerate(['p1','p2','p3','p4']):
    assert a(str(wins[key][0]))<Y[i]<a(str(wins[key][1]))
for i,key in enumerate(['m1','p5','m4']):
    l,r,p=wins[key]
    assert l==D(['.3778','.5198','.8658'][i]) and r==D(['.47258','.86458','1.02858'][i])
    assert p>D(['.325','.36','.193'][i])
Z=a('1.432')
ell=a('.416')
assert R<Z and a('1.09')*Z.sqrt()/pi<ell
A=8*Z*Z.sqrt()*pi**3*(1+(a(25)/2)**3)/1536
B=4*pi*pi*a('.432')/48
K=a('.432')/2*ell**3*(A*ell+B)
assert K<a('3.51') and u*a('3.51')<a('1.81')
assert a('1.81')/128**4<a('6.75e-9')
print('quartic log constant upper',K.str(16))
print('PASS')
