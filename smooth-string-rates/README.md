# Quadratic and cubic rates for uniform spectral approximation by smooth symmetric strings

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)

Preprint supplement v1.1.0 · 28 December 2026 · [CC BY-NC 4.0](LICENSE.md)

For a fixed reference rank m, one family of smooth, symmetric, strictly single-well strings approximates the entire target list. For 0 < s² ≤ 1/128, the relative supremum error is between s²/(8r) and 15s² for m = 2r, and between s³/8 and 45s³ for m = 2r−1 ≥ 3. The construction keeps the adjacent nominal square-root-density ratio s⁶. A short central layer is present only for even m.

The error includes ranks below m. For odd m the lower estimate already holds at rank 1. The rates describe the constructed families. No optimal exponent over all admissible strings is asserted.

## Version 1.1.0

The supplement now covers the mathematical results of Sections 1–8. The statement and constants of Theorem 1.1 are unchanged. The 28 mathematical modules of [v1.0.1](https://github.com/serabing-hash/chatgpt/tree/72d5c210f238c2caaaa47bfcc326c368721bf394/smooth-string-rates) remain unchanged. The other 32 modules include the following proofs.

| Paper | Entry points |
|---|---|
| Remark 5.3 | [Three.lean](Three.lean) and [Identities.lean](Identities.lean) give both roots for m = 3 and the signed and absolute limits with coefficient 4/π. |
| Remark 6.3 | [Complete.lean](Complete.lean) gives the variational comparison on the same families as the main theorem. Read Rate.Variation.Closed and full63 together. |
| Rayleigh characterization | [MinMax.lean](MinMax.lean) and [Limits.lean](Limits.lean) prove attainment and identify the infimum of suprema with the square of the actual frequency. |
| Layer transport | [Affine.lean](Affine.lean), [Match.lean](Match.lean) and [Charts.lean](Charts.lean) give the two integral factors and inverse maps on the energy space. |
| Corollary 8.1 | [Power.lean](Power.lean) and [Together.lean](Together.lean) prove the contrast exponents and the simultaneous comparison on the same spectrum. |
| Further details | [Details.lean](Details.lean) and [Limits.lean](Limits.lean) include signed obstructions, exceptional ranks and the high-rank limit. |

[Zenodo version series](https://doi.org/10.5281/zenodo.25705434) · [Statement index](STATEMENTS.md) · [Audit guide](AUDIT_README.md) · [Results](logs/summary.txt)

## Reproduce

Use Linux with Bash, GNU coreutils, Python 3, elan, Git and network access for Lean 4.19.0 and mathlib v4.19.0. In a clean checkout run

~~~sh
python3 -m pip install python-flint==0.9.0
sha256sum -c MANIFEST.sha256
bash replay.sh
~~~

For the recorded run, Lean 4.19.0 was already on PATH and the compiled mathlib v4.19.0 and its pinned dependencies were on LEAN_PATH. In that configuration replace the last command with

~~~sh
RATE_MATHLIB_READY=1 bash replay.sh
~~~

Keep project objects off LEAN_PATH. The script builds the mathematics from source and reports a fresh temporary directory containing the results. Expect exit status zero and **Release audit PASS**. The Python diagnostics are separate from the Lean proofs. See [AUDIT_README.md](AUDIT_README.md) for failure criteria and independent checks.

## Earlier corrections

Version 1.0.1 distinguished the largest rank in a frequency bracket (16,000,000,128) from the largest rank used as a ratio witness (16,000,000,112). ListCheck, Explicit, Contrast and Squared link the paper to the target list, explicit density, contrast identity and squared frequency ratios.

## Where to start

| Mathematical component | Lean sources |
|---|---|
| Physical equation, positivity, symmetry and ordering | Polar.lean, Rebuild.lean, Ranks4.lean |
| Angular ODE, dependence on frequency, reflection and nodal bijection | Shoot4.lean, Roots4.lean, Sturm4.lean, Ranks4.lean |
| Step transfer, index blocks and rank-uniform trapping | Kernel104.lean, Jump.lean, Phase.lean, Index.lean, Window.lean |
| Smooth transition and strict well | Smooth4.lean, Make4.lean |
| Layer estimates, comparison and normalization to the unit interval | Local4.lean, Link4.lean, Unit4.lean |
| First-rank and tail obstructions, transfer of lower bounds | Sharp.lean, Odd.lean, Lower4.lean |
| Normalization, supremum and final family theorems | Uniform.lean, Result4.lean, Families4.lean |
| Auxiliary phase comparison and change of coordinates | Flow.lean, Physical.lean |

In the code a = r−1. A Boolean true selects the even reference rank. Rate.Actual encodes an exhaustive list of positive Dirichlet frequencies and the existence of a normalized solution with exactly j−1 internal nodes. Rate.smoothEven and Rate.smoothOdd locate the lower bounds. Rate.evenFamily and Rate.oddFamily make the order of the quantifiers explicit. Rate.firstMode handles m = 1 separately.

The [earlier single-well string supplement](https://github.com/serabing-hash/chatgpt/tree/main/single-well-strings) is useful for comparison. The present proof does not import code from that folder. The author used OpenAI ChatGPT and Codex for mathematical exploration, preparation of the manuscript, programming and verification.
