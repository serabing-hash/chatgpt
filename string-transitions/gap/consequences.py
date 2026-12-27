"""Direct interval checks after verify_gap.py and the global upper certificate."""
from flint import arb,ctx
if not __debug__: raise RuntimeError("Use Python without -O")
ctx.prec=112
D,T=arb("0.078315"),arb("0.08961456")
pi=arb.pi()
u,v=arb("0.512287"),arb("0.51228065")
d0=pi-pi/(2*v)
assert D-d0>arb("0.003003")
assert pi/(2*(pi-D))>arb("0.51278287652")
assert (pi/2-T/59)/(pi-D)>arb("0.51228703807")>u
print("D-d0(v)",D-d0)
print("limiting score lower bound",pi/(2*(pi-D)))
print("odd n >= 59 lower bound",(pi/2-T/59)/(pi-D))
print("cutoff at u",T/(u*(D-pi+pi/(2*u))))
print("PASS")
