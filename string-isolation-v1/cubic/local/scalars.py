"""Rational checks for the rounded absorptions in the cubic proof."""
from fractions import Fraction as q
if not __debug__:raise RuntimeError("assertions required")
R=q('1.432');H=q('1e-7');A=q('1.01e-7')
assert R**4*q(22,7)*2/q('.99999')**2<40
err=q('1.44')*13*q('3.24')*H*q('1.2')
assert err<q('7.3e-6') and err*(1+q('4.67'))/(1-err)<q('.0001')
assert 1/((1-2*H)*(1-err)**2)<1+q('.00002')
assert q('1.001')*(18+q('.432')*217)<113
assert R*(q('1.5')*12+113)<190
assert (2*1100)**2*q('.56')*q('.432')*H<q('.344')**2
assert 1-q('.344')-q('.9')*q('.44')-100000*A/3>q('.25')
assert q('.01')-2*190*18*A-q('500.9')*q('.88')*A/3>q('.009')
assert q('1.001')*2*R*18+q('.432')*500+q('.56')*1000<840
assert q('1.001')*R*(2+q('.432')*217)*169*2+q('.56')*50000<80000
assert 18+(500*18+2*169)*190*A<19
assert 500*420+40000<260000
assert 18*q('.56')*A<q('1.1e-6')
assert 15*260000**2*q('.56')*A*A<q('.006')
assert 30*q('1.1e-6')*19<q('.00063') and 30*q('1.1e-6')*502<q('.017')
assert q('.25')-q('.006')>q('2.017')*q('.10')
assert q('.009')-q('.00063')>q('2.017')*q('.004')
assert q('.1')/(12*q('.44')*36)>q('.0005')
assert q('.000125')/(40*q('1.001')**3)>q('.000001')
print('PASS rational absorption and conversion constants')
