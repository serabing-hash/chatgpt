# An isolated first jump and an upper bound for the varying length


## Statement and inputs

Take any global optimizer at any contrast in
$$
 1.431121215\le R\le \exp(4\cdot .08961456).
$$
On the half-string use the reverse optical coordinate $y=c\int_x^1\sqrt\rho$, with $c=t_2$. Let $a,b$ be the first and last points of the support of the rise probability $d\mu=d\log\sqrt\rho/(2T)$, where $T=(\log R)/4$. Then
$$
 .4028<a<.43958,\qquad \mu(\{a\})>.1535,\qquad
 \operatorname{supp}\mu\cap[0,.442]=\{a\},\qquad b<.9825.
$$
Thus the first rise from the midpoint is a single isolated jump. Its density ratio is greater than $R^{.1535}$. In addition,
$$
 \int y\,d\mu(y)<.707,\qquad
 \operatorname{diam}_x(\operatorname{supp}|d\rho|)<1/5 .
$$
The last bound refers to the ordinary physical half of length one. No common location of that interval is asserted across designs. The number and types of subsequent changes remain undetermined.

Use this supplement, active/Proof.md, including its notation $V$, $E_j$, $\gamma_n$ and $H$, its equation (2), and the eight submeasures indexed 0 through 7. These are consequences of the earlier six-test equivalence, cap, relocation and mass windows, with no layer count assumed. In particular the contrast is full,
$$
 .358<a<b<1.012,\quad .07884<d=\pi-L<.0804,\quad
 .51228065<V<.51228091,\quad .08961455\le T\le.08961456 .
$$
Here $L$ is the optical length. Each support point is an interior maximum of $H$, and ranks 5, 7 and 11 have score $V$. The numerical statements below use these inputs only. Run the three scripts in this directory with Python 3, assertions enabled, and python-flint 0.9.0.

## 1. A two-contact obstruction

For an interval $[u,v]$ define
$$
 \mathcal B_{u,v}f=\int_0^1 6z(1-z)f(u+(v-u)z)\,dz .
$$
For $F$ with Lipschitz second derivative, two integrations by parts give
$$
 \frac{(v-u)^3}{6}\mathcal B_{u,v}F'''
 =(v-u)(F'(u)+F'(v))-2(F(v)-F(u)). \tag{1}
$$
The right side vanishes for two maxima in the interior. The weight in this average is a probability symmetric about $1/2$, with variance $1/20$.

In both directions we use $t=nV$ for each $n\in J=(5,7,11,13,23,25)$ and
$$
 k_t(z)=\sin(2z)-\sin(2tz)/t\quad(z\ge0),
 \qquad k_t(z)=0\quad(z<0).
$$
The second derivative is Lipschitz. For $0<z\le .096$,
$$
 k_t'''(z)=8(t^2\cos(2tz)-\cos(2z))\le 8(t^2-1),
$$
since $z\le tz<\pi/2$. Third derivatives under the integral are used a.e. The formula follows by integrating the bounded third derivative first, then applying Fubini. In particular atoms of $d\mu$ do not introduce an extra term.

### Forward test

Put $F=H$, $h_t(y)=\sin(2y)+\sin(2ty)/t$, $d\eta=2T\,d\mu$. The forward identity is
$$
 F(y)=\sum_n\gamma_n\left[h_t(y)-\int k_t(y-r) E_n(r)\,d\eta(r)\right]. \tag{2}
$$
At $a$ the integral and both its first and second derivatives vanish. The mandatory interval of index 2 gives $a<.43958$. Before $y=.442$ the rise mass is at most $.446$, since groups 3, 4, 5, 6 and 7 lie later. The inequality $|dE_n|\le E_n\,d\eta$ from $E_n(0)=1$ bounds the integral of $E_n\,d\eta$ there by $\exp(2T\cdot .446)-1<.084$. This holds also along jumps using the continuous rise parameter.

For $a\in[l,u]$, $a<v\le.442$, write $m=(a+v)/2$. The rankwise contribution to $\mathcal B_{a,v}F'''$ before the weight $\gamma_n$ is bounded below by
$$
 J_n=\inf_{l\le m\le(u+.442)/2} h_t'''(m)
 -\frac45(1+t^4)(.442-l)^2-8(t^2-1)\cdot .084. \tag{3}
$$
Indeed $|h_t^{(5)}|\le32(1+t^4)$, so Taylor expansion about the midpoint and the variance give the displayed allowance. The verifier isolate.py uses §2 below to show
$$
 \mathcal B_{a,v}F'''>1.8
 \quad\text{for every }a<v\le .442 . \tag{4}
$$
Equation (1) excludes any second contact in this interval. More precisely, $s\mapsto (F(a+s)-F(a))/s^2$ has derivative greater than $.3$ there by (1). Its value at $s=.442-a$ is nonpositive and its limit at zero is $F''(a)/2$. Hence $H''(a)<-.6(.442-a)<-.001$. All of the mandatory mass in $(.4028,.43958)$ lies at $a$, which proves the first three assertions.

In fact $a$ is the only maximizing contact in $[0,.442]$. If a contact $a'\in[.358,a)$ existed, the same forward proof would apply with $a'$ in place of $a$, since the integral terms vanish there too. Equation (4) with $v=a$ then contradicts (1). Earlier still, $H'>0$ on $[.191,.358]$ by the prior active/endpoints.py test for the free derivative. On $[0,.191]$ the same positivity follows from $\cos(2y)>.92$, $\cos(14Vy)>0$ and $\gamma_7>.469$.

### Reverse test

Set $d_V=\pi-\pi/(2V)$, $\delta=d-d_V\in(.0035,.0051)$, $x=y+\delta$, and $B=b+\delta$. In this subsection $x$ denotes the shifted optical variable only. Define
$$
 F(x)=H(x-\delta)/E_0(L),\quad
 \lambda_n=\gamma_n E_n(L)/E_0(L),\quad
 h_t(x)=\sin(2(x+d_V))+\sin(2tx)/t.
$$
The $\lambda_n$ are probabilities by the energy identity. At $L$ all mode values vanish, hence $Y_j(L)=0$, $X_j(L)=E_j(L)$. Integrating the rotation system backwards gives
$$
 F(x)=\sum_n\lambda_n\left[h_t(x)-
 \int k_t(r-x)\frac{E_n(r-\delta)}{E_n(L)}\,d\eta(r-\delta)\right]. \tag{5}
$$
Here the measure is translated with its argument. The terminal mixed sine changes sign because $2t(\pi-d_V)=n\pi$ with $n$ odd. The ground forcing is combined with the mixed forcing by $E_0=\sum_n\gamma_nE_n$. At $B$ the integrals vanish through the second derivative.

Suppose $B\ge.986$. Take a contact $p$ from the translated interval 7, so $.922\le p\le.976$. The length $B-p$ is at most $.096$. To the right of $p$ the rise mass is at most $.314$, using the first and middle mass groups, with total $.3255+.3605=.686$. The reverse energy ratio integrated against the rise is thus bounded by $\exp(2T\cdot.314)-1<.058$. In $-F'''$ the integral still contributes with sign $-k_t'''$. For $B\in[l,u]$, put $D=u-.922$ and
$$
 P(m)=8\cos(2(m+d_V)),\qquad Q(m)=8t^2\cos(2tm).
$$
A lower bound for each rank in $\mathcal B_{p,B}(-F''')$ before its weight is
$$
 J_n=\inf_{(l+.922)/2\le m\le(u+.976)/2}
 \left[P(m)-P(m)_+D^2/10+Q(m)-Q(m)_+(tD)^2/10\right]
 -8(t^2-1)\cdot.058 . \tag{6}
$$
Indeed each cosine average equals the midpoint cosine times an average of a centered cosine, by symmetry. That factor lies between $1-\omega^2 D^2/10$ and 1 for the cosine with angular frequency $2\omega$, by $\cos z\ge1-z^2/2$. With §2 the script terminal.py proves $\mathcal B_{p,B}(-F''')>3$, contradicting (1). Hence $b=B-\delta<.9825$.

## 2. Replaying the inequalities

The two verifiers contain explicit lists of rows. The cells in isolate.py start at $.358$ and end at $.440$. In terminal.py they start at $.986$ and end at $1.018$. Each row supplies the next right endpoint, a coefficient $C$, probes $(x_i,d_i)$ and corrected contacts $(j,z_j,w_j)$ in the specified mandatory windows. In isolate.py the contact index is always 5, positions are in thousandths and weights and $C$ are decimal strings. In terminal.py the cell endpoints and $z_j$ are in ten-thousandths, probes in thousandths, weights and $C$ in thousandths. The windows W in both scripts use positions in thousandths and masses in ten-thousandths. Enlarge intervals outward after clipping to the already proved support limits. For terminal.py also translate by $\delta$ before rounding.

Write $e$ for $a$ or $B$ and $z_0=(l+u)/2$. For each occurrence take any contact $p_j$ in its window. Put $w_0=\sum d_i-\sum w_j$. The inequality used is
$$
 0\le U=w_0(F(e)+(z_0-e)F'(e))+A
 +\sum_j w_j(F(p_j)+(z_j-p_j)F'(p_j))-\sum_i d_i F(x_i),
$$
where $A=-CF''(a)$ forward and $A=CF'(B)$ backward. Indeed $A\ge0$, all corrected heights equal the same maximum and $d_i>0$. The sign of $w_0$ is immaterial.

For each rank the verifier bounds its contribution to $U$ from above by $U_n$ before multiplication by its probability. It maximizes the free terms for $e$ and the $p_j$ separately. There is no integral at the endpoint $e$. For the integrals at the other sites, fix a rise position $r$, maximize each corrected kernel in its contact variable and add all probe kernels. Use the largest resulting upper bound $M$ on each of the eight intervals. Add $2T$ times its mass times $\max(Me^{2T},Me^{-2T})$, valid for either direction by the energy differential. Finally verify $J_n-U_n>1.8$ forward or $>3$ backward for every rank. Summing against the probability proves the claims.

All computations use Arb at 96 bits. The endpoint $e$ and midpoint $m$ are covered by closed intervals of length $.00005$. In the other contact variables and in $r$ use the lattice step $h=.001$. For $f$ equal to the free or kernel function, the second and a.e. third derivative bounds are $B_2=4(1+t)$ and $B_3=8(1+t^2)$. Linear interpolation of $f(p)+(z-p)f'(p)$ costs at most $(B_2+L_z B_3)h^2/8$ with $L_z=\max|z-p|$, since its second derivative is $-f''+(z-p)f'''$. The same allowance applies in $r$, and $B_2h^2/8$ for an uncorrected probe. Apply interpolation first to the sum in $r$ at fixed contact positions, then maximize over contacts at its endpoints. No regularity of the maximized function is used. All strict tests are on balls, with only diagnostic output converted to floats.

## 3. From an optical mean to the physical length

We use the two binding mixed ranks $n=5,11$. With $t=nV$ their terminal equations imply
$$
 \int\sin(t(\delta+2y))\,d\mu(y)
 \ \ge -\frac{\sin(t\delta)+e^T-1-T}{T}. \tag{7}
$$
For a direct derivation, shoot from the midpoint in a complex mixed coordinate $Z$ with $Z(0)=1$ and argument equal to the phase minus its initial antinode angle. Propagation through an optical distance $s$ multiplies by $e^{its}$. A rise of mass $m$ multiplies the real part by $e^{Tm}$ and the imaginary part by $e^{-Tm}$, since the tangent scales by the reciprocal impedance ratio. Thus the jump acts by $Z\mapsto \cosh(Tm) Z+\sinh(Tm)\overline Z$. The full expansion has positive coefficients summing to $e^T$. Its term without conjugations has coefficient at least one and phase $tL$. Each term with exactly one conjugation, at $y$, has coefficient at least $Tm$ and phase $t(L-2y)$. Take real parts at $L$, which vanish in total. After multiplication by $\sin(n\pi/2)$ the selected parts are $\sin(t\delta)$ and $Tm\sin(t(\delta+2y))$. Removing unit and linear coefficients leaves total coefficient $e^T-1-T$, proving (7). The inequality extends from step measures by weak approximation, keeping the total rise fixed. The continuous integral on the left passes to the limit and the terminal transfer converges by the bounded-coefficient first-order system in optical length, since the monotone impedances converge a.e. One may keep $L,t$ fixed in this approximation and include the vanishing terminal residual before the limit.

Set $c_5=.2312$, $c_{11}=.0308$. Apply (7) and bound the integral of
$$
 y+\sum_{n=5,11}c_n\sin(nV(\delta+2y))
$$
by the sum of the eight submeasure masses times their interval suprema. The script length.py uses cells of width $.0001$ and the full $\delta$ interval. The result after adding the error terms of (7) is $\bar y=\int y\,d\mu<.707$.

Write $S=\int_a^b e^{-\eta(y)}\,dy$, with $\eta=\log\sqrt\rho$. Convexity gives $e^{-2Ts}\le1-(1-e^{-2T})s$ on $[0,1]$. Integrating with $s=\mu([a,y])$ and interchanging the order gives
$$
 S\le b-a-(1-e^{-2T})(b-\bar y).
$$
The physical length is $S/(a+S+(L-b)e^{-2T})$ because the two exterior plateaus have impedances $1$ and $e^{2T}$. Substitute $.4028$ for $a$, $.9825$ for $b$, $.707$ for $\bar y$ and $\pi-.0804$ for $L$ in the upper estimate. Each substitution increases the bound. The resulting value is below $.19982$.

## 4. Finite witnesses at the third event

Use the notation $V_k^{(j)}$ of Compression.md in this supplement. At $R_3$, for either the six-test or the full objective and all $N\ge1$,
$$
 0\le V-V_{2N}^{(j)}<.069/N^4,\qquad
 0\le V-V_{2N+1}^{(j)}<.060/N^4 .
$$
In particular, an unrestricted gain above $6.75\cdot10^{-9}$ over the reference would give a strict gain with at most 111 jumps per half, by taking $N=55$ in the second estimate.

Here are the changes to the earlier proof. Use a physical interval of length $\ell=.2$ containing the support. All quadrature nodes lie in its original support hull, so the outer plateaus persist along each density chord. In particular the high-density plateau has length at least $1-.9825\sqrt{1.432}/\pi$, by $c\ge\pi/\sqrt R$ in the original maximizer. Thus the optical length before frequency scaling along every chord is at least
$$
 P=1+(1-.9825\sqrt{1.432}/\pi)(\sqrt{1.431}-1).
$$
The total phase correction has absolute value at most $T$ by the phase derivative in log impedance, bounded by $1/2$. Therefore $c\le c_0=(\pi+T)/P$ and $t_n\le t_0=(25\pi/2+T)/P$ throughout the chords for all six tests. The two error coefficients of Compression.md become
$$
 A_0=8(1.432)^{3/2}(c_0^3+t_0^3)/1536,\qquad
 B_0=4c_0^2\cdot .432/48.
$$

In the even case compress the full physical drop probability. In the odd case keep the isolated first atom unchanged and apply quadrature to the rest. That atom has physical drop mass greater than $(1.431^{.1535}-1)/.432>.13$. Denote the total mass being compressed by $m$, at most 1 or $.87$ respectively, and the corresponding submeasure by $\nu$. The quantile probability is
$$
 \frac{3\,dx}{4\ell}+\frac{A_0\,dx+B_0\,d\nu}{4(A_0\ell+B_0m)}.
$$
For a cell of width $h_i$ and mass $m_i$, the same arithmetic-geometric mean argument gives $h_i^3(A_0h_i+B_0m_i)\le\ell^3(A_0\ell+B_0m)/N^4$. In the odd case take the left or right edge of the interval at the retained atom, so it never contributes to the interior variation of a cell. This is possible since that atom is the endpoint of the support nearer the midpoint and the fixed-end plateau exceeds $.2$. Thus the earlier positive-kernel argument still uses only $m_i$ in the open cell. The resulting log-score error bound is
$$
 \frac{.432}{2}\,m\,\ell^3(A_0\ell+B_0m)/N^4 .
$$
The coefficients are below $.134$ and $.117$ respectively. Multiplication by $V$ proves the displayed score estimates, checked by length.py. For $N\ge2$ the earlier equality of restricted optimal values applies. For $N=1$ constant density suffices directly. The finite-witness estimates do not decide whether any strict gain exists.
