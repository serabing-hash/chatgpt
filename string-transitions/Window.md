# Parameter and certificate bookkeeping

Write $T_+=0.08961456$, $R_+=\exp(4T_+)$ and $R_-=1.431121215$. Throughout $R_-\le R\le R_+$,
$$
 T_+-10^{-8}<(\log R_-)/4\le T=(\log R)/4\le T_+ .
$$
The logarithm inequality is checked by the rank verifier. Here $a=\pi/2$, $d=\pi-c\int\sqrt{\rho}$, $d_z=\pi-a/z$, $v=0.51228065$ and $u=0.512283$. Frequency units are relative to $c$.

## Logical order for the six-rank result

1. At $R_-$ the earlier bridge.py proves feasibility even for the full problem at a score strictly above $v$. Nesting suffices for the rest of this interval. All arguments below are applied to an arbitrary maximizer of the six-rank minimum. The structural proof in ranks/Proof.md uses just six ranks and gives $d\ge d_v-T/(25v)>0.0682$. The unreflected plateau and full contrast are therefore justified for these optimizers.
2. The auxiliary control labelled 1 in ranks excludes $[0.0682,0.07532]$. Its eighth multiplier vanishes identically. It imposes no index-1 constraint. Apply the original cubic gap calculation at $v$ from gap/Gap.md, covering $[0.07531,0.078315]$. These ranges overlap. The transfer proof uses only the six lower inequalities, the structure and the stated domains. In particular no lower bound assumed from the infinite tail is being applied to a reduced optimum.
3. At $R_+$ the upper certificate contradicts six ratios at least $u$ on a maximizing density with $d>0.078315$. The maximum, attained by compactness, is strictly below $u$. By nesting this holds at every parameter of interest.
4. For each of the other 22 odd indices between 3 and 57, add one reversed inequality at $u$ to the six lower inequalities at $v$. Each case is impossible by ranks/Proof.md. Higher indices are handled together by the phase inequality. This establishes coincidence of maximizing sets as well as values.
5. The two separate calculations dmin and dmax exclude the outer parts of the remaining $d$ interval. Each applies already at the finite maximizers. Neither is needed to bootstrap steps 2 to 4.

## Allowance for moving T

The transfer estimate and interpolation are derived in upper/Proof.md. Its table uses exactly $T_+$. In the other three new tests ranks, dmin and dmax we prove the chamber upper inequality at $T_+$ with enough margin for a change of $T$ while keeping the certificate arguments $x,y,z,d$ fixed. The common spatial and deficit domains cover the corresponding domains at all required $T$. The controls including the envelope correction do not vary with $T$. The distribution of draws may depend on $T$ because the final sign holds pointwise.

For $S=\sinh T$ and $C=\cosh T-1$, we have $S<0.091$, $C<0.0041$ and $S'=1+C$, $C'=S$. Each sine component in the bracket of the estimate has absolute derivative in $T$ at most
$$
 CS+(1+C)+S(1+C)<2.
$$
This includes the negative extra sine. The component $C^2/2$ costs $CS$. The quadratic envelope component $J(r)$ of the estimate, with $\alpha=0.44$ and $0\le r\le W\le3.006$, has derivative bounded by
$$
 \tfrac12(S^3+2CS(1+C))(W^2+2\alpha W)
 +2CS\alpha^2+3C^2S\alpha W <2 .
$$
Every multiplier row is a convex combination of nonnegative control rows. Hence the additional allowance
$$
 2\cdot10^{-8}\max_i \sum_j U_{ij}
$$
covers a full cyclic average, using the corrected rows actually supplied to the verifier. It is added before upward integer rounding. All spatial and $d$ interpolation estimates need only be taken at $T_+$. For ranks the rounding term is $1700/10^{10}$, and for the nine-column tests it is $1500/10^{10}$. The previous FC gap test has its own independent variation bound over a larger interval.

## Contrast labels and finite verification

The right endpoint $R_+$ is a convenient upper limit for the verification. It differs from the third local event $R_3$. The latter lies in the interior of the window. The full-window six-index assertion gives no reduction to those six at much smaller contrasts. For instance the small-contrast branch has rank 9 active.

