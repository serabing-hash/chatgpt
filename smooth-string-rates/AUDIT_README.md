# Verification guide for v1.1.0

Read the [paper](https://doi.org/10.5281/zenodo.25705434) with the [source map](README.md). This release contains the Lean development and its verification material. The paper and its TeX source are deposited separately. All positive ranks are covered for each chosen member of the family. The rates describe that construction. Optimality across all densities, historical priority and the correctness of numerical programs are outside the proof.

## 1. Statement and build

Follow README.md. The program verify.py runs in a fresh directory. It selects 60 mathematical modules and compiles them in dependency order with warnings treated as errors. The other five Lean files are audit drivers. Recheck.lean is the retained historical checker. Replay60.lean is used for this release. No compiled project files are distributed.

Inspect Rate.DD, Actual, specific, deviation, Result and the explicit family statements. The order of quantifiers matters. One density works for every observation rank. Rank zero is an indexing convention. In the contrast conclusion check the right-hand filter at zero and the restriction a ≥ 1 in the odd case. In Remark 5.3 the constant 4/π concerns the unsmoothed step model.

## 2. Kernel and proof dependencies

Audit4, CheckAll and Audit60 list 28, 31 and 100 named results, respectively. Each axiom list must be a subset of propext, Classical.choice and Quot.sound. Replay60 collects the mathematical declarations, imports their external dependencies in a fresh environment, rejects added axioms and replays the safe declarations. The two replays use the same Lean implementation. Inspect [the dependency report](logs/kernel.txt) and compare the two runs by name sets. Of 684 declarations, 627 are safe. The other 57 are runtime auxiliaries. The traversal rejects unsafe or partial dependencies and sorryAx for each of 142 selected roots. The set of roots is distinct from the axiom list.

For the direct comparison read Bracket, Tight, Cross, Shifted and Steps. For the variational proof inspect these links in Rate.Variation.

- Energy, Picone, Nodal and Glue use the integral primitive and a square-integrable velocity. On each nodal interval the trial function vanishes at the two ends. Cauchy–Schwarz controls the quotient at a simple zero.
- Rayleigh and MinMax give the dimension argument and a minimizing space built by independent multiples of the mode on its nodal intervals. Limits identifies the infimum of individual suprema. The quotient is energy over weighted mass. The spectral value is the square of the frequency.
- Seam, Flight, ReflectStep, Stair, Chunks and Raised construct the comparison modes. Check the node count, continuity of the state and one-sided differential equations across jumps.
- Affine, Match, Aligned and Charts use inverse coordinate slopes. For forward slope σ, the energy scales by 1/σ and the mass by σ. The two maps invert each other on closed cells for values and on half-open cells for velocities.
- Envelope, Variational, Literal and Complete transfer the forms and identify the reflected representatives. The dependency checks for full63 require the nodal, variational and affine proofs and exclude the direct angle inequality and the abstract comparison lemmas of Forms. Read first63, even63 and odd63 for the parameter choices.

## 3. Attempts to falsify the implementation

The four tests in negative.py and seven in mutate.py modify copies in the fresh directory. Each changed source must fail with an elaboration error. Inspect the Wrong and Fault reports. These expected failures test sensitivity of the supplied proofs. They are not counterexamples to the paper.

The numerical checks use python-flint 0.9.0. See logs/arb.txt for 525 brackets and 30 witnesses, logs/rank_trace.txt for the two largest indices, logs/angle_test.txt for the midpoint computation and logs/targets.txt for the sharper checks. The file independent.py tests 320 piecewise linear paths in rational arithmetic and compares 2,880 interval counts from tridiagonal inertia and full transfer at 1,536 bits. Algorithms share Arb. Finite tests cannot establish an infinite-rank conclusion.

## Decision and independent review

PASS requires matching hashes, a successful build, the specified axiom and replay results, all expected rejections, successful numerical checks and agreement with the paper. HOLD applies to absent prerequisites, missing evidence or an unresolved correspondence. FAIL applies to a reproducible contradiction, an unexpected axiom, or an incorrect bound. Stop on any unexpected error. A missing compiler is not a mathematical contradiction.

A second reviewer can begin with the paper alone. Write down the quantifiers, the exceptional ranks, the two contrast powers and the direction of each coordinate change before reading the source. Compare them with the printed statements, inspect the proof dependencies, then rebuild without the recorded project outputs. Record any extra hypothesis, unattained bound or change of index. The recorded checks are internal reproducibility tests and do not certify external peer review.
