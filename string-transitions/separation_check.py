"""Arithmetic in Separated.md. Use pi < 22/7 and sqrt(.615) < .785."""
from fractions import Fraction as f
if not __debug__:raise RuntimeError("assertions required")
a=f(4,5)
d=f('.432')
assert f('.785')**2>f('.615')
assert f(27,256)*4<1
assert f('.51228091')*f('.117')/a**4<f('.147')
assert f('.785')*d*f(22,7)*f('.2')*f('.87')/(4*f('.64'))<f('.073')
assert d*f('.117')*f(22,7)/a**4<f('.4')
assert f('.073')/50**2+f('.4')/50**4==f('.000029264')<f('.00003')
assert f('.147')/50**4==f('2.352e-8')
print('PASS separation and error constants. No optimization of W_N.')
