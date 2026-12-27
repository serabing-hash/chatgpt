"""Check the low-contrast root is the start of the continued design."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'tubes'),str(base/'low27')]
import query,design
from flint import arb as A
if not __debug__:raise RuntimeError('Assertions required')
z=design.predictor(6)[0][0]
L1=sum(p*(1-x) for p,x in zip(z[4:8],z[:4]))/2
T=z[-1]-A.pi()*L1
B=T/2-z[-2]/8
c,h,p=query.block(0,0)
assert (c-h).contains(0)
v=query.evalps(p,-query.B1)
bound=max(abs(a-b).upper() for a,b in zip(v,z[:14]+[T,B]))
assert bound<query.RADIUS
assert bound<A('3e-32')
print('PASS zero-contrast matching, displacement',bound.str(10))
