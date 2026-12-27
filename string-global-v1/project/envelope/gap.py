"""Combine strict transfer bounds with the independently checked monotone normalized loss."""
from pathlib import Path
import sys,json
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'tubes'))
from query import A,pi,seeds,score
if not __debug__:raise RuntimeError('Assertions required')
data=json.loads((root/'controls.json').read_text())
assert len(data)==30
dmax=seeds[2][-1]+A(0,'1e-24')
T3=dmax.log1p()/4
assert A('.08961')<T3<A('.089615')
ans=[]
for i,(g0,u) in enumerate(data):
    a=A(3*i)/1000
    b=A(3*(i+1))/1000 if i<29 else T3
    _,ga=score((4*a).expm1())
    _,gb=score((4*b).expm1() if i<29 else dmax)
    g=A(g0)/10**8
    assert A('.84')<gb and gb<ga and ga<g and g<A('.845')
    diff=g-gb
    bound=b*pi*diff/(2*(pi-b*g)**2)
    assert diff<A('.000602') and bound<A('.000009')
    print(i,ga.str(10),gb.str(10),g.str(10),bound.str(9))
    ans.append(bound)
assert max(x.upper() for x in ans)<A('8.972e-6')
print('PASS every cell, upper bound on absolute score loss',max(x.upper() for x in ans))
