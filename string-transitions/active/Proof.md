# Three mandatory active frequencies at every global design


## Statement

Use the symmetric, half-monotone string of Pointwise.md, with $c=t_2$, $f_n=t_n/(nc)$ and $V$ the maximal minimum over the odd indices from 3. In the full window
$$
1.431121215\le R\le \exp(4\cdot.08961456)
$$
**every global optimum satisfies $f_5=f_7=f_{11}=V$.** The other three tests cannot be discarded in the maximization problem but this proof alone does not force each of them to bind. Neither a five-layer restriction nor identification of the global solution with any local branch is assumed. The result includes non-atomic variations. In particular, a strictly improving competitor at the third event exists if and only if there is one for which $f_5=f_7=f_{11}>v_*$ and $f_{13},f_{23},f_{25}$ are at least this common score: for necessity take a global maximizer, for sufficiency use Theorem 1 of Pointwise.md.

Use the earlier six-index equivalence, cap, mass window and relocation certificates in this supplement. A maximizer has
$$
.51228065<V<.51228091,\qquad T=(\log R)/4\in[.08961455,.08961456].
$$
It uses full contrast. On the physical half let $x$ increase from the fixed end to the midpoint. Normalize the positive Dirichlet ground mode $u$ on this half and the mixed modes $v_n$ by $\int_0^1\rho v^2\,dx=1$ for every mode. Take any supporting probability $q$ on the active subset of $J=(5,7,11,13,23,25)$, extended by zero elsewhere. Such weights exist: writing the density as $1+(R-1)m([x,1])$, the derivatives of the active log scores along probability chords from $m$ are $(R-1)/2$ times the integrals of $G_n(x)=\int_0^x(u^2-v_n^2)$ against the chord direction. Separate the convex cone of these derivatives from the strictly positive orthant, as in the stationary system in the main paper and four/Theorem.md. Thus $G=\sum q_n G_n$ attains its global maximum on the support of the density variation. Define
$$
e_0=(u'(1)/c)^2,\qquad e_n=v_n(1)^2,\qquad \gamma_n=q_n e_n/e_0 .
$$
All $e_j$ are positive. The vector $\gamma$ is a probability, and the enclosure obtained here is
$$
.161<\gamma_5<.305,\quad .469<\gamma_7<.633,\quad .026<\gamma_{11}<.234,
\quad \gamma_{13}+\gamma_{23}+\gamma_{25}<.203,\quad
\gamma_{23}+\gamma_{25}<.147. \tag{1}
$$
These numbers are for the midpoint energy weights, distinct from the original $q$.

## An exact integral contact test

Use reverse physical length $s=1-x$, optical length $y=c\int_0^s w\,ds$, $w=\sqrt\rho$ and rise coordinate $\eta=\log w$. Thus $d\eta=2T\,d\mu$ with the probability $\mu$ of Pointwise.md. For each mode divide its value by $\sqrt{e_j}$ and call the result $U_j$. Its relative frequency is $b_0=1$ or $b_n=nV$ for an active index. Set $D_j=\partial_s U_j/(cb_j)$ and
$$
 E_j=(D_j^2+w^2 U_j^2)/w,\quad
 X_j=(D_j^2-w^2 U_j^2)/w,\quad Y_j=2U_jD_j .
$$
Initial triples at the midpoint are $(1,1,0)$ and $(1,-1,0)$ respectively. At a jump interpolate in $\eta$ at fixed $y,U_j,D_j$. In differential form the exact equations are
$$
 dE_j=-X_j\,d\eta,\quad dX_j=-2b_jY_j\,dy-E_j\,d\eta,
 \quad dY_j=2b_jX_j\,dy .
$$
For general monotone profiles one can use the completed graph parametrized by $y+\eta$. Both coordinates are then Lipschitz, and the equations follow from the chain rule a.e. including the vertical segments. Since $|X_j|\le E_j$, one has $e^{-2T}\le E_j\le e^{2T}$.

Before division by $e_j$, the energy $w E_j e_j$ has differential $v_j^2 d\rho$, with $v_0=u$. For its difference between ground and the $q$-average of mixed energies this differential vanishes since $g=G'=0$ on the interior support. The difference is zero by integration on the physical half, each energy integrating to two by parts. This also holds through vertical segments since the multiplying values remain fixed. Evaluation at the midpoint proves $\sum\gamma_n=1$, and at every point $E_0=\sum\gamma_n E_n$.

Set $H=Y_0-\sum\gamma_n Y_n/b_n$. Then
$$
 dH=-4w g\,dy/e_0=4c\rho\,dG/e_0 .
$$
Consequently $H$ has the same maximizing contacts as $G$: $H-4c\rho(G-\max G)/e_0$ is constant since $(G-\max G)d\rho=0$. Also $H'$ in $y$ exists and vanishes at each contact, including jumps by continuity of $g$ and boundedness of $w$.

Write $h_b(y)=\sin(2y)+\sin(2by)/b$ and $k_b(r)=\sin(2r)-\sin(2br)/b$ for $r\ge0$, extending $k_b$ by zero for $r<0$. Integrating the rotation equations for $X_j,Y_j$ by variation of constants, and using the energy identity in the forcing term, gives
$$
 H(y)=\sum_{n\in J}\gamma_n\left[h_{b_n}(y)-
 \int k_{b_n}(y-r) E_n(r)\,d\eta(r)\right].\tag{2}
$$
At atoms the integral includes the entire vertical segment. Zero-weight indices may be assigned $b_n=nV$ and arbitrary $E_n$ in the stated bounds. The kernels are $C^2$, so the first derivative of (2) can be used directly. This linear representation is exact even when earlier layers modify the amplitudes of every subsequent mode.

## Certification

Partition $\mu$ into eight nonnegative submeasures with the following masses and containing intervals, using the indicated zero-based numbering.
 
| ID | interval | mass |
|---|---|---|
| 0 | [.191,1.279] | .1205 |
| 1 | [.3778,.47258] | .1720 |
| 2 | [.4028,.43958] | .1535 |
| 3 | [.5198,.86458] | .3125 |
| 4 | [.5533,.72078] | .0145 |
| 5 | [.72115,.86358] | .0335 |
| 6 | [.8658,1.02858] | .1150 |
| 7 | [.9188,.97058] | .0785 |

Take the masses of rows 2, 4, 5 and 7 first, splitting atoms if necessary. Complete the broader disjoint groups 1, 3 and 6, then take the remainder in 0. This is possible by Pointwise.md Theorem 2 and Relocation.md. For each of 2, 4, 5, 7 choose a contact $p_i$ in its interval. For any nonnegative weights $a_j,d_l$ with equal sums, arbitrary real $z_j$ and optical probes $x_l$,
$$
 0\le Q=\sum_j a_j[H(p_{i_j})+(z_j-p_{i_j})H'(p_{i_j})]-\sum_l d_lH(x_l).
$$
The term in brackets equals the maximum. The derivative correction reduces the variation due to the unknown contact position. Each three-line block of dual.txt gives an objective row $c_*$ of six coefficients, then triples $(i_j,z_j,a_j)$, then pairs $(x_l,d_l)$, rescaling the last weights to have the same sum as the first. All weights are finally divided by $10^7$.

Use (2) and fix a rank $n$. Denote by $B_n$ an upper bound on its contribution to $Q$ before multiplication by $\gamma_n$. For the free terms, maximize the corrected $h_b$ at each contact separately and subtract the probes. For the integral terms maximize the function
$$
 \sum_j a_j[-k_b(p_{i_j}-r)-(z_j-p_{i_j})k_b'(p_{i_j}-r)]
 +\sum_l d_l k_b(x_l-r)
$$
over the allowed contact positions and $r$ in each submeasure interval. At a fixed $r$ the contact positions may be maximized independently even if a contact index repeats. For an upper bound $M$ so obtained, add $2T$ times the corresponding mass times $\max(Me^{-2T},Me^{2T})$ to the free-term bound. The inequality
$$
 c_*\cdot\gamma\ge \sum_n\gamma_n(c_{*,n}-B_n)\ge\min_n(c_{*,n}-B_n)
$$
follows because $\sum_n\gamma_n B_n\ge Q\ge0$.

The verifier enlarges all contact and submeasure intervals outwards to the lattice of step $h=.0005$. Both functions $h_b,k_b$ have absolute second and a.e. third derivatives bounded by $B_2=4(1+b)$ and $B_3=8(1+b^2)$, respectively. The second derivatives are Lipschitz. In the contact variable the second derivative of $f(p)+(z-p)f'(p)$ is $-f''+(z-p)f'''$ a.e., so use $(B_2+L B_3)h^2/8$ for linear interpolation, with $L$ the greatest possible $|z-p|$. In the integral variable $r$ use the same allowance for each corrected term and $B_2h^2/8$ for each probe. Interpolate the sum at fixed contact positions in $r$ before maximizing contact positions at its endpoints. No smoothness of a maximum of functions is required. When a comparison probe is numerically indistinguishable from $r$ within $10^{-18}$, the bound $|k_b'|\le4$ permits the $10^{-15}$ enclosure in the code. All other arithmetic uses Arb with the full enclosures of $T$ and $V$. The floating values on the progress lines are for display only. The final strict comparisons apply to balls.

Run `python -B verify.py` with python-flint 0.9.0 in this directory. The input rows suffice for the proof without regenerating the numerical proposals. This is an internal computer-assisted implication of the stated earlier estimates, with no priority or external-review claim.

## Consequences for the full support and finite witnesses

Every global maximizing profile in the same contrast window, measured in its own reverse optical coordinates, satisfies
$$
 \operatorname{supp}\mu\subset(.358,1.012).
$$
In particular **the entire variation on a physical half of length one is confined to some interval of length less than $1/4$**. This is not a statement about a common physical interval for distinct profiles.

Indeed let $a,b$ be the first and last contacts belonging to the support, respectively. Before the first rise the integral term in (2) vanishes. Hence
$$
 0=H'(a)/2=\sum_n\gamma_n(\cos(2a)+\cos(2nVa)).
$$
At the other end let $L=\pi-d$ be the optical length and $d_V=\pi-\pi/(2V)$. The earlier transfer bounds give $.07884<d<.0804$. On the last free interval $[b,L]$ all modes end at zero, so $X_j(b+)=E_j(L)\cos(2b_j(L-b))$. Since $n$ is odd, the mixed cosine equals $-\cos(2nV(b+d-d_V))$. Thus
$$
 0=-H'(b)/2=\sum_n\gamma_n E_n(L)[-\cos(2(b+d))-\cos(2nV(b+d-d_V))].
$$
Use (1) and $E_n(L)\in[e^{-2T},e^{2T}]$. The first sum is positive on $[.191,.358]$ and the last is positive on $[1.012,1.279]$ by endpoints.py. These intervals exhaust what is needed by the earlier relocation bound.

The script encloses each sum over closed subintervals of length $.0001$ using Arb. For a term with unknown energy factor use the lower energy when the cosine sum with its sign is positive and the upper energy otherwise, retaining a valid lower endpoint also if its sign is unresolved. Minimize the resulting lower bounds against the probability vector by assigning the lower masses of (1), then adding the remaining mass in order of increasing cost, respecting singleton and nested group caps. To see exactness, in any prefix of the sorted indices the greedy vector has placed the largest possible residual mass on this prefix. Each index for which addition was blocked belongs to a saturated cap contained in or containing every intersecting cap. If the total is not saturated, the inclusion-maximal saturated caps covering the processed indices are disjoint, and have no assigned residual mass outside the prefix. No other feasible vector can have more residual mass in those caps. If total mass is saturated then the same conclusion is immediate. Summation by parts gives the minimal cost. All masses in this calculation are integer thousandths.

Since $c\ge\pi/\sqrt R$, the physical support diameter is less than $.654\sqrt{1.432}/\pi<.250$. Substitute $\ell=.250$ in the quantile-cell argument of Compression.md in this supplement. The log-score coefficient becomes $<.458$ and the score coefficient $<.235$. At the third event for the full problem and its at-most-$2N$-jump restriction one obtains
$$
 0\le V-V_{2N}<.235/N^4\quad (N\ge1).
$$
Here for $N\ge2$ the six-test and complete restricted values agree as in Compression.md; at $N=1$ the constant density suffices. In particular if there is a gain above $6.75\cdot10^{-9}$ then at most 154 jumps suffice to witness some strict gain, by taking $N=77$. No fixed jump count is claimed to rule out arbitrarily small gains. Run `python -B endpoints.py` after the multiplier test above.

## A global sensitivity law without assuming uniqueness

For any two allowed contrasts $R'<R''$ in this window one has
$$
 .0218(R''-R') < V(R'')-V(R') < .0274(R''-R'). \tag{3}
$$
In particular a possible change of maximizing structure cannot flatten the optimal value in this range. This does not imply differentiability at a transition.

At almost every interior point $R$ the function $V$ is differentiable. Indeed it is Lipschitz by the fixed probability parametrization $1+(R-1)m([x,1])$: for the same $m$, changing $R'$ to $R''$ changes each log-frequency by a number in $[-\tfrac12\log(R''/R'),0]$ by min-max. The log-ratios, their minimum and the maximum over $m$ are uniformly Lipschitz as well.

At such a point take any maximizer. One can choose a supporting $q$ above such that $V'/V=\max G/2$. For clarity, consider the convex cone of vectors indexed by the binding members of $J$ with components
$$
 \frac{R-1}{2}\int G_n\,d[\lambda(\sigma-m)]
 +b\left(\frac12\int G_n\,dm-\frac{V'}{V}\right),
 \quad \lambda\ge0,\quad \sigma\text{ a probability},\quad b\in\mathbb R.
$$
It cannot contain a strictly positive vector, since changing $m$ along the given chord with speed $\lambda$ and $R$ with speed $b$ would beat the differentiable six-test global value. Here the inactive finite tests retain slack and the equality with the full optimal value holds on both sides. Separation gives $q$, the same maximizing contact condition by taking $b=0$, and the desired equality by taking $\lambda=0$ and both signs of $b$.

At the fixed end $H(L)=G(0)=0$, where $G$ is still expressed in physical $x$. The constant in the identity relating $H$ and $G$ is therefore $H(a)=4cR\max G/e_0$. The original ground energy integrates to two, so $e_0\int_0^L E_0\,dy=2c$. Thus the exact derivative is
$$
 V'=\frac{V H(a)}{4R\int_0^L E_0\,dy}.
$$
To check (3), use $.358<a<.43958$ (the upper bound by the mandatory inner window at ID 2). Enclose $H(a)$ using $\sum\gamma_n h_{nV}(a)$ for the upper bound and $\sum\gamma_n[h_{nV}(a)+(.416-a)h'_{nV}(a)]$ for the lower bound. Both expressions are equal to the same contact height. The greedy calculation above applies to each interval of length $.0001$.

For the denominator, integrate $dE_0=-X_0d\eta$ and use variation of constants for $X_0$. The result is
$$
 \int_0^L E_0\,dy=L-\int(L-z)\cos(2z)\,d\eta(z)+\mathcal E,
 \quad 0\le\mathcal E\le 2T^2 e^{2T}(L-.358).
$$
Indeed the error term integrates $(L-z)\cos(2(z-r))E_0(r)$ over ordered pairs in the continuous rise parameter, earlier at $r$ and later at $z$. Its cosine is nonnegative by $0\le z-r\le .654<\pi/4$, and the ordered triangle has area $2T^2$. This includes pairs inside a single jump. The function $(L-z)\cos(2z)$ decreases on $[.358,1.012]$ since $L-z>2$ and $\sin(2z)>.6$. Bound the integral from the endpoints of each of the eight intervals, clipped to the new support. Running `python -B slope.py` gives $.0218<V'<.0274$ a.e. Integrating proves (3).
