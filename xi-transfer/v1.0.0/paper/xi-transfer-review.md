# Referee notes for Prime resonance and short layers in weighted Ising chains

Jongmin Choi · Preprint v1.0.0 · 22 December 2026

This is a self-check and a suggested route through the proof. Independent mathematical review is pending.

## First point to examine

Read Lemma 8.1 together with the passage from (8.2) to (8.5). The issue is uniformity when both the number of layers and the number of generators increase. An error smaller than every fixed inverse power of log T can still be magnified by a superpolynomial sum of absolute Fourier coefficients.

1. Check the disk induction with the actual minimum gap. The margin is h times the gap length. The error in a perturbed layer ratio is bounded by a constant times epsilon divided by the square of the minimum margin. The next gap restores the margin, so this error is incurred locally.
2. Check that the logarithm is the sum of holomorphic logarithms of first coordinates with positive real part. A nonvanishing entry on an annulus alone would be insufficient.
3. Check that the large disk in the scalar parameter controls the Taylor remainder. The small entrywise disks are used only to extract finitely many coefficients at zero. No assertion of convergence at the physical perturbation is needed for that multivariate series.
4. Check that the gap errors are paid against a supremum bound before Laurent truncation. Lemma 6.1 then treats the full truncated polynomial at each translation. The translated exceptional set may vary, while the same prime weight is used for all terms.

## Proof map

| Location | What to verify | Failure mode to exclude |
|---|---|---|
| Definition 2.1 and Proposition 3.1 | Rank tails vanish using log F(u) = O(u log u) after the limits in the block truncation. | Assuming that compactness supplies the selected geometry. |
| (4.1)–(4.4) | Free boundary terms cost O(1) per cut. Complementary free increments are nonnegative. | Reversing the sign of Z or discarding a term of unknown sign. |
| (5.1)–(5.6) | Equality implies the zero restriction before the contour shift. The resonator is normalized on the actual interval. | Assuming RH to prove the obstruction or replacing the local mean by the discrete diagonal without error. |
| (6.1)–(6.4) | Subset records include cardinality. The translated shift cancels and the rational height bound uses the square of the rank parameter. | Counting separate shifts with unrelated prime weights. |
| (7.1)–(7.3) | The integrated variation is uniform in flip mass. Both vertical lines share one window. | Using the mass-dependent derivative bound as a uniform estimate. |
| (8.6)–(8.7) | The ordinary mean uses exact holomorphic join factors. Only an upper bound on individual layer contributions is needed. | Applying Cauchy–Riemann to the fitted phase or asserting an absolute bound on the signed statistic. |
| (9.1)–(9.3) | The tree stops at small subtrees. The Gaussian comparison is applied after linearizing the phase. | Multiplying a sum over spatial nodes by their count or omitting large-product costs. |
| Theorem 10.1 and (10.3) | 4/5 + 9/50 < 1, 21/100 > 9/50 and 1/20 < 9/100. | Including an incomplete group or charging core energy to the side intervals. |
| Section 11 | A finite list of prime modes can coexist. Smoothing preserves convergence on fixed compact sets. | Inferring uniformity on unbounded windows from finite examples. |

## Finite evidence

- The grid recurrence and 256-path enumeration agree in rational arithmetic. The arithmetic model has 15 supported integers and 127 reduced ratios.
- The two insertion identities are tested at 82 complex arguments. The three cosine coefficients use coordinate restrictions. The 96-layer test includes the error of circle quadrature in its residual.
- The tests cannot establish the estimates as T tends to infinity. They do not check the location of zeta zeros or give a proof for arbitrary limiting measures.

The source contains 73 distinct labels, 103 internal reference commands and six cited bibliography entries. The supplied version was compiled in three passes. All original material is licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/).
