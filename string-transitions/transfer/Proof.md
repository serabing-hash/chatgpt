# A cubic upper certificate for the third candidate event

## Scope

Use the finite-maximizer argument in ranks/Proof.md and the transfer representation of Section 10 of the main paper. The result is an upper bound for all monotone symmetric designs. Its proof relies on those structural statements. The lower bound requires the separate construction, and neither equality nor the layer count of a global optimizer follows from the certificate.

For the contrast $R_+=\exp(4\cdot0.08961456)=1.43112126725614\ldots$,
$$
V(R) < 0.512287 \qquad (1\le R\le R_+).
$$
It is enough to check the endpoint by nesting of the design classes. Write $v=0.512287$, $T=0.08961456$, $S=\sinh T$, $C=\cosh T-1$. If a maximizer achieved at least $v$, scale to $c=1$, put $d=\pi-L$ and $d_0=\pi-\pi/(2v)$. The structural theorem and phase bound give $d_0\le d\le T$ and positive even and odd transfer measures $P_e,P_o$ on $[d,\pi-d]$, with masses $1+C,S$. The zero-flip term contributes mass at least one at $d$, also in weak limits. Write $U=P_e-\delta_d$ and $P=P_o/S$. The latter is a probability.

## Eliminate the leading even remainder exactly

For a starting coordinate $Z_0$, the end coordinate is $a(t) Z_0+b(t)\overline{Z_0}$ where $a$ and $b$ are respectively the even and odd terms of the transfer formula. Each phase rotation and each hyperbolic drop has real determinant one. Thus $|a(t)|^2-|b(t)|^2=1$ for every real $t$. The same identity passes to the common weak limit. Uniqueness of Fourier transforms of finite measures gives the autocorrelation identity
$$
P_e*\widetilde P_e-P_o*\widetilde P_o=\delta_0,
$$
where the tilde denotes reflection about zero. Indeed the factors $e^{\pm i\pi t}$ have modulus one and each autocorrelation is even. Testing against $h(d+|s|)$ and expanding the atom gives, for every continuous $h$,
$$
2\int h\,dU
= S^2\,\mathbb E h(d+|X-Y|)
-\iint h(d+|x-y|)\,dU(x)dU(y)
$$
with $X,Y$ independent of law $P$. The identity includes coincident points.

## A necessary inequality involving three independent draws

Let $n$ run over $5,7,11,13,23,25$ in this order, $f(x)=(\sin x,(\sin(nv(x-d_0)))_n)$ and $a(x)=(-\sin x,(\sin(nv(x-d_0)))_n)$. The DD equation gives a zero first component of $\int a\,dP_e+\int f\,dP_o$, and all six others are nonnegative by the winding test $T+25v(T-d_0)<\pi$. The preceding identity applied componentwise to $a$ implies $\mathbb E B_d(Y,Z)\ge0$ for independent draws, where
$$
B_d(y,z)= a(d)+\frac S2(f(y)+f(z))
       +\frac{S^2}2 a(d+|y-z|)+\frac{C^2}2\mathbf 1.
$$
In fact the omitted signed double integral has components bounded in absolute value by $C^2/2$ after its factor of one half.

Use the five rows of u512287_4.txt as exact decimal control points of a quartic vector Bernstein polynomial $\lambda(x)$ in $(x-l)/W$, where $l=0.0753$, $W=2.991$. Every component is nonnegative. Independent draws $X,Y,Z$ of law $P$ must therefore satisfy $\mathbb E H_d(X,Y,Z)\ge0$, where
$$
H_d(x,y,z)=\frac13\sum_{\mathrm{cyc}}\lambda(x)\cdot B_d(y,z).
$$
This uses the product of two expectations. Using a dependent multiplier without the third draw would invalidate the implication. The verifier proves strict negativity throughout the larger box $l\le d\le0.08962$, $x,y,z\in[l,l+W]$, which contradicts the necessary inequality. No optimality of the fitted multipliers is needed.

## How the continuum verification works

Run `python verify.py` in this directory with NumPy and python-flint, without optimization flags. The code uses Arb enclosures and signed integer arrays. The small diagnostic numbers printed for sampled nodes are not used to decide the sign.

1. Let $m_j$ be the componentwise largest absolute control coefficient of the $j$th derivative of $\lambda$, computed by finite differences for $j=0,1,2$. Write $t=(1,(nv)_n)$ and $A=(0.08962,(nv(0.08962-d_0))_n)$. On each ordered chamber, the sum of absolute spatial Hessian entries is bounded by
$$
M_x=m_2\cdot(A+S+S^2/2+C^2/2)
  +2(S+S^2)m_1\cdot t+(S+2S^2)m_0\cdot t^2 .
$$
Here scalar additions are componentwise. The three terms come from two derivatives on the multiplier, one on each factor and two on the bracket, respectively. For the second derivative in $d$ a bound is $M_d=m_0\cdot[(A+S^2/2)t^2]$. These majorants also bound the sums of the separate entrywise suprema. Absolute values in the kernel use the smooth one-sided formula in each chamber.

2. Check nine equally spaced $d$ endpoints. A linear interpolation in $d$ costs at most $M_d ((0.08962-l)/8)^2/8$. For a spatial cube of side $h$ the error is at most $M_x h^2/8$. To see this, order the coordinates and intersect the cube with that chamber. Dyadic cubes have aligned coordinate intervals that are either disjoint in their interiors or equal. In equal intervals the ordering cuts out a simplex with vertices at cube corners. Hence each point is a convex combination of corners in its chamber. Taylor expansion about the point cancels first-order terms and the second moments of the coordinate deviations are at most $h^2/4$. The mixed moments obey the same bound by Cauchy–Schwarz. The code takes the maximum over all eight corners, which is safe. Symmetry permits keeping only cubes with ordered lower indices. The recursion tests all nonexcluded children until each retained region has been bounded.

3. The fixed point scale is $10^8$. Each multiplier and each of the four bracket terms has absolute componentwise rounding error below two units, checked using Arb. Each multiplier is below two, while the true bracket has absolute entries below $0.4$ from the displayed bounds on $A,S,C$. The dot product error is below $7(2\cdot8+0.4\cdot2)/10^8 <120/10^8$, using the rounded multiplier and the true bracket. Integer products and their sums fit signed 64-bit arithmetic. Even a whole cyclic sum in units of $10^{16}$ is bounded by $3\cdot7\cdot2(0.25+0.1+0.1+0.01)<20$. The code compares this sum to the downward-rounded negative of the full interpolation and rounding allowance times $3\cdot10^{16}$. Strict exclusion at every box establishes the claim.
