# Exactly which odd ranks must be retained near the third event


Use the symmetric string and previous six-test notation. On the half-interval $[0,1]$ the density is nonincreasing with $1\le\rho\le R$. Reflect about 1 and use Dirichlet endpoints at 0 and 2. For the frequencies of $-u''=t^2\rho u$, set $f_n=t_n/(n t_2)$, $I=\{3,5,7,\ldots\}$, $J=\{5,7,11,13,23,25\}$ and $V_B=\max_\rho\inf_{n\in B} f_n$ for nonempty $B\subset I$. Write $V=V_I$. Maxima exist by compactness in $L^1$ and upper semicontinuity of the infimum.

**Theorem.** For every $R\in [1.431121215,\exp(4\cdot0.08961456)]$ one has
$$
 V(R)<0.51228091,\qquad V_B(R)=V(R)\quad\Longleftrightarrow\quad J\subseteq B.
$$
When equality holds the maximizing sets coincide. Thus $J$ is the unique smallest sufficient family. This statement does not force all six ranks to bind at each maximizing profile. It does not identify the maximizer.

**Proof of the upper bound.** By nesting use only the right endpoint, with $T=0.08961456$. Use Theorem C as established in Window.md in this supplement, including the dmin and dmax certificates. Thus $V=V_J$, and any maximizer uses full contrast, has the initial ground plateau required by the transfer calculation, and has optical deficit $d\in[0.07884,0.0804]$. Assume all six tests pass there at $v=0.51228091$. The winding test $T+25v(T-d_0)<\pi$ holds for $d_0=\pi-\pi/(2v)$. The same autocorrelation calculation as six-test upper/Proof.md (1)–(3) requires the following cyclic average to have nonnegative expectation at three independent draws from the normalized odd transfer measure.

Set $S=\sinh T$, $C=\cosh T-1$, $l=.07831$, $W=2.985$, $\alpha=.44$. For $s\in[l,l+W]$ define $f(s)=(\sin s,(\sin(nv(s-d_0)))_{n\in J})$ and define $a$ by the same formula with its first component negated, extending both formulas to the real line. Use the nine-component control $U=(\lambda,b,q)$ defined below. With $r=|y-z|$ put
$$
 G(x,y,z)=\lambda(x)\cdot\big[(1-C^2/2)a(d)+S(f(y)+f(z))/2+S^2 a(d+r)/2\big]+C^2 b(x)/2
 +q(x)\big[CS^2(r^2-2\alpha r)/2+C^2(\alpha^2+\alpha CW)\big].
$$
Indeed each row has nonnegative entries and satisfies $\lambda\cdot(a(d+r)-a(d))\ge-b-qr^2$ over the whole range. This bounds the negative even-measure self-correlation term via the quadratic moment estimate. The expectation of each of the three cyclic summands is nonnegative.

The file d18a.txt supplies 20 rows. The program enlarges $b$ as needed using a rectangular interpolation bound with 512 intervals in $r$ and 5 in $d$, exactly as in the earlier upper proof. Divide $[l,l+W]$ into 18 equal intervals. On interval $i=0,\ldots,17$ take the quadratic Bernstein interpolation of $(U_i+U_{i+1})/2,U_{i+1},(U_{i+1}+U_{i+2})/2$, replacing the first and last outer averages by $U_0$ and $U_{19}$. This is a convex combination of certified rows.

The verifier shows $[G(x,y,z)+G(y,z,x)+G(z,x,y)]/3<0$ everywhere on the spatial box and deficit interval. It uses the per-interval second derivative estimates in this supplement dmin/Proof.md, with the exact right endpoint contrast, hence no variation allowance. For clarity, for a segment let $M_0,M_1,M_2$ bound the absolute values and first two derivatives of its controls, componentwise, by Bernstein differences. For the first seven components of the bracket put $t=(1,(nv)_n)$, $A=(.0804,(nv(.0804-d_0))_n)$, $H_0=A+S+S^2/2$, $H_1=(S+S^2)t$, $H_2=(S+2S^2)t^2$. Include the bounds $C^2/2,0,0$ for the eighth component, and $CS^2(W^2+2\alpha W)/2+C^2(\alpha^2+\alpha CW),2CS^2(W+\alpha),4CS^2$ for the ninth. On each ordered chamber the sums of absolute spatial Hessian entries and the pure deficit second derivative of one term are bounded respectively by
$$
 M_2\cdot H_0+2M_1\cdot H_1+M_0\cdot H_2,\qquad
 (M_0)_{1:7}\cdot((A+S^2/2)t^2).
$$
Average over three cyclic terms. Multiply each bound by its squared mesh width divided by eight. This uses linear interpolation in $d$ on each of three equal subintervals and vertex interpolation on each clipped spatial cube. Equal dyadic intervals form ordered simplices, whose vertices are cube vertices. At an interior point, interpolation by such vertices cancels the linear Taylor terms and each coordinate variance is at most the squared side divided by four. Cauchy–Schwarz bounds the mixed errors. Cubes with disjoint interiors in the three coordinate intervals are handled by sorting, including shared boundary points by continuity.

The integer scale is $Q=10^{12}$. The nine products incur total error below $1500/Q$ because each multiplier has rounded magnitude below 20 and error below $2/Q$, and the true bracket has magnitude below 1 and error below $8/Q$. With pads rounded up in units $1/Q$, the raw sum of three products scaled by $Q^2$ is compared against $-3Q$ times the pad. Sums before multiplication fit 64-bit signed integers and product sums fit signed 128-bit integers. All four deficit nodes pass, using at most level 9 of the permitted 10. The strict negative average contradicts the expectation condition. This proves the cap.

**Proof of necessity.** At the left endpoint choose the explicit designs in witness.py, whose first three rows reuse the earlier six-test constructions. The last three rows use just three drops each. Measure optical distance $y$ from the midpoint in units with $t_2=1$. Put $T=\log(1.431121215)/4$. At positions $y_i$ raise the impedance from its initial value 1 by successive factors $\exp(2Tp_i)$, with the last $p_i$ completing the sum to one. For a test frequency $t$ start with correction $D=0$. At each rise use
$$
 D\gets D+\arctan\frac{h\sin(2(ty_i+D))}{1-h\cos(2(ty_i+D))},
 \qquad h=\pm\tanh(Tp_i).
$$
This follows from multiplying the tangent of the ground phase by the rise factor. In the mixed case subtract the initial $\pi/2$ from the phase so its tangent is multiplied by the reciprocal. The plus sign selects the ground case. The correction always has magnitude at most $T$ by integrating the phase derivative with respect to log impedance, bounded by $1/2$. Choose optical length $L=\pi-D_+(1)$, beyond the last rise. The ground phase then ends at $\pi$. Divide each optical length by its impedance and rescale to unit physical length. This keeps frequency ratios unchanged.

For every omitted rank the script checks $j(\pi/2-vL)-D_-(jv)>0$ for every retained odd rank through 127 and the opposite sign for the omission. It also proves the omitted score is below .51228065 in each case. The lifted phase increases strictly with frequency by positive plateau lengths and increasing jump maps. For the remaining tail $129(\pi/2-vL)>T$ gives a uniform lower score bound $(\pi/2-T/129)/L>v$. The certified strict lower scores are

| Omitted | Retained infimum exceeds |
|---:|---:|
| 5 | .5134685 |
| 7 | .5133226 |
| 11 | .5125193 |
| 13 | .51228209 |
| 23 | .51228168 |
| 25 | .51228155 |

These same profiles remain feasible throughout the interval. If $B$ misses any member of $J$, its optimum therefore exceeds the cap even if every other odd index is kept. Conversely, if $J\subseteq B\subseteq I$, sandwich the pointwise objectives and apply the previous equality of the two endpoint maximizing sets and values. This proves the theorem.

**Local interpretation.** At the five-layer branch at $R_3$ let $A$ be the six rows of derivatives of $\log f_n$ in the four positions and three independent masses. The bordered regularity in the stationary system in the main paper and four/Theorem.md gives rank five and $\ker A^\top=\mathbb R q$ with $q>0$, $\sum q_i=1$. For each $j$ the vector $\mathbf 1-e_j/q_j$ lies in the image of $A$. A direction realizing it strictly increases all five retained active scores and decreases the omitted score. Nonbinding ranks retain slack by the finite checks and the uniform phase tail. The explicit comparisons above prove the stronger global indispensability statement without assuming this local branch is global.

**Reproduction.** On Linux with Python 3, NumPy, python-flint 0.9.0 and a C++17 compiler supporting signed 128-bit integers, run `sh run.sh`. The controls and witness designs are inputs. Their discovery by numerical optimization is unnecessary for verification. A failed inequality aborts the run. The logical dependencies and the proof of the autocorrelation identity are in Window.md and upper/Proof.md.
