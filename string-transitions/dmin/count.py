from flint import arb as A,ctx
from sys import argv
ctx.prec=112
D=A(argv[1]); n=int(argv[2])
T=A('.08961456')
u=A('.512283');pi=A.pi()
score=(pi/2-T/n)/(pi-D)
print('T',T,'d threshold',D,'tail floor',pi/(2*(pi-D)))
print('For n >=',n,'odd the score exceeds',score)
if not score>u:raise ArithmeticError("score separation")
