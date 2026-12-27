# A quadratic estimate on the even transfer remainder

## Claim and inputs

Use the symmetric monotone string problem and notation of the earlier cubic upper and strict-gap certificates. In particular $V$ is the optimal infimum of the normalized odd frequency scores $t_n/(nt_2)$, for odd full-string ranks $n\ge3$. The admissible density contrast is **at most** $R$. Put
$$
 T_+=0.08961456,\quad R_+ = \exp(4T_+),\qquad v=0.512283 .
$$
Then **$V(R)<v$ for all $1\le R\le R_+$**. This includes the enclosed third candidate event. Its feasible score is a separate lower bound. This certificate does not prove that the candidate is globally maximizing or that the global transition occurs there.

Only the earlier structural theorem, transfer representation and strict-gap certificate are needed. To make the dependence explicit, the strict-gap input states that for $0.08961452\le T\le 0.08961456$, if $V(e^{4T})\ge0.51228065$, then each global maximizer has $d>0.078315$. This implication does not use any upper estimate on $V$. The verifier checks that $T_+$ lies in this interval and $R_+>1.43112121752519$.

By nesting, treat $R_+$ only. Suppose $V(R_+)\ge v$. Take a maximizer, normalize $c=t_2=1$ and let $d=\pi-L_{\rm opt}$. The previous input and phase bound give
$$
 .078315\le d\le .089615 .
$$
Write $C=\cosh T_+-1$, $S=\sinh T_+$, $l=.07831$, $W=2.985$ and $I=[l,l+W]$. Let $P_e=\delta_d+U$ and $P_o=SP$ be the positive even and odd transfer measures on $[d,\pi-d]\subset I$, with $U$ of mass $C$ and $P$ a probability measure. Let $X,Y,Z$ be independent with law $P$. Use $r=|Y-Z|$.

## A sharper inequality

The two complex coefficients of a terminal transfer have squared moduli differing by one because the transfer has real determinant one. They are the Fourier transforms of the even and odd measures, up to phase and reflection. Thus $P_e*\widetilde P_e-P_o*\widetilde P_o=\delta_0$, where the tilde denotes reflection about zero. This also holds for monotone limits by weak convergence. Testing at $h(|s|)$ gives
$$
 2\int h(x-d)\,dU(x)=S^2\mathbb E h(r)
 -\iint h(|x-y|)\,dU(x)dU(y). \tag{1}
$$
All differences have magnitude at most $W$. With $m_j=\int (x-d)^j\,dU(x)$, $j=1,2$, it follows that
$$
 m_1\ge (S^2\mathbb E r-C^2 W)/2,\qquad
 m_2\le S^2\mathbb E r^2/2.
$$
For $\alpha=.44$, use $m_1^2\ge 2\alpha C m_1-\alpha^2 C^2$ to obtain
$$
 \tfrac12\iint (x-y)^2\,dU(x)dU(y)
 =C m_2-m_1^2\le \mathbb E J(r),
 \qquad J(r)=\tfrac{CS^2}{2}(r^2-2\alpha r)+C^2(\alpha^2+\alpha CW). \tag{2}
$$
The negative square in (2) is important in keeping the estimate sharp.

Use $n=5,7,11,13,23,25$ in this order, $d_0=\pi-\pi/(2v)$,
$$
 f(x)=(\sin x,(\sin(nv(x-d_0)))_n),\qquad
 a(x)=(-\sin x,(\sin(nv(x-d_0)))_n).
$$
The ground equation and the sign of the mixed transfer at $nv$ give $\int a\,dP_e+S\mathbb E f(Y)\ge0$ componentwise. As in the earlier certificate, the winding test is $T_++25v(T_+-d_0)<\pi$.

For each of the eight rows of v283.txt, denote the first seven entries by $\lambda_i$ and the last two by $b_i,q_i$. All are nonnegative. The code increases $b_i$ if needed until, over the full ranges of $d$ and $0\le r\le W$,
$$
 \lambda_i\cdot(a(d+r)-a(d))\ge-b_i-q_i r^2. \tag{3}
$$
Form the degree-seven Bernstein average of the rows with parameter $(x-l)/W$, denoted by $(\lambda(x),b(x),q(x))$. This preserves (3). Apply (1) to each component of $a(d+\cdot)$, then apply (3) and (2) to bound the subtracted double integral. For every fixed $x\in I$ the necessary result is $\mathbb E G(x,Y,Z)\ge0$, with
$$
 G(x,y,z)=\lambda(x)\cdot\left[(1-C^2/2)a(d)+\tfrac S2(f(y)+f(z))+\tfrac{S^2}2 a(d+|y-z|)\right]
 +\tfrac{C^2}2 b(x)+q(x)J(|y-z|).
$$
Consequently the cyclic average $H=(G(x,y,z)+G(y,z,x)+G(z,x,y))/3$ must have nonnegative expectation under three independent draws. The verifier proves $H<0$ on the full box, contradicting this requirement.

## Continuum verification

Run `sh run.sh` on Linux with Python 3, NumPy, python-flint and a C++17 compiler supporting signed 128-bit integer arithmetic. Use the supplied parameters. The floating-point search that selected the raw controls is not needed. The defining decimal inputs are interpreted using outward-rounded Arb balls.

* The test of (3) uses 512 equal subintervals in $r$ and five in $d$. For $t=(1,(nv)_n)$, bounds on the pure second derivatives of its left side plus $q_i r^2$ are $\lambda_i\cdot t^2+2q_i$ and $2\lambda_i\cdot t^2$, respectively. Add each bound times its squared mesh size divided by eight to compensate for linear interpolation in the two coordinates. The script uses the larger of the initial $b_i$ and the certified needed correction. The printed decimals for the corrected coefficients are only diagnostics.

* Denote by $M_j$ the nine entrywise bounds on the multiplier row and its derivatives of orders $j=0,1,2$. These follow by taking maxima of the absolute Bernstein controls and their successive differences scaled by $7/W,6/W$. Set $A=(.089615,(nv(.089615-d_0))_n)$. Bounds for the first seven bracket entries, the sum of their absolute spatial first derivatives and the sum of their absolute spatial second derivatives, respectively, are
$$
 H_0=A+S+S^2/2,\quad H_1=(S+S^2)t,\quad H_2=(S+2S^2)t^2 .
$$
For the eighth entry the corresponding bounds are $C^2/2,0,0$. For the ninth they are $CS^2(W^2+2\alpha W)/2+C^2(\alpha^2+\alpha CW)$, $2CS^2(W+\alpha)$ and $4CS^2$. Thus the sum of the separate entrywise spatial Hessian suprema on each ordered chamber is bounded by $M_x=M_2\cdot H_0+2M_1\cdot H_1+M_0\cdot H_2$ with these appended entries. The pure $d$-derivative bound is $M_d=M_{0,1:7}\cdot[(A+S^2/2)t^2]$, with the first seven components taken inclusively. Operations inside the brackets are componentwise.

* For each of the nine $d$ samples the code covers spatial cubes in the chamber $x\le y\le z$. The cyclic average is symmetric, so this suffices. At a given subdivision level dyadic coordinate intervals either coincide or have disjoint interiors. Clipping a cube to the chamber makes equal intervals into ordered simplices with cube corners as vertices. Expand at the point being enclosed, then average the corner expansions using convex weights for that point in its chamber. First derivatives cancel and each coordinate variance is at most $h^2/4$ for side $h$. Cauchy–Schwarz gives the same bound for mixed absolute moments. Taking all eight corner values as possible maxima is safe. The spatial interpolation error is at most $M_x h^2/8$ and the linear interpolation error in $d$ is at most $M_d((.089615-.078315)/8)^2/8$. No differentiation across a nonsmooth diagonal occurs.

* The integer scale is $Q=10^{10}$. Each multiplier entry and each of the four vectors making the bracket are rounded with error below two units, checked by Arb. The rounded multiplier has absolute entries below 20 in original units and the true bracket below one. The dot product error is under $9(20\cdot8+2)/Q<1500/Q$. The total allowance is rounded upward in units $10^{-12}$. For the cyclic sum in units $Q^{-2}$ the exclusion threshold is its negative times $3Q^2/10^{12}=300000000$ using the integer allowance. Each short sum fits signed 64-bit, and all scaled dot products and threshold products fit signed 128-bit. The verifier branches on exact integers. If any finest cube is not excluded it fails without a conclusion.
