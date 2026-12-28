# Quadratic and cubic rates for uniform spectral approximation by smooth symmetric strings

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)

Preprint supplement v1.0.1 · 28 December 2026 · [CC BY-NC 4.0](LICENSE.md)

For a fixed reference rank m, one family of smooth, symmetric, strictly single-well strings approximates the entire target list. For 0 < s² ≤ 1/128, the relative supremum error is between s²/(8r) and 15s² for m = 2r, and between s³/8 and 45s³ for m = 2r−1 ≥ 3. The construction keeps the adjacent nominal square-root-density ratio s⁶. A short central layer is present only for even m.

The error includes ranks below m. For odd m the lower estimate already holds at rank 1. The rates describe the constructed families. No optimal exponent over all admissible strings is asserted.

## Changes in v1.0.1

The largest rank in a frequency bracket is 16,000,000,128. The largest rank used as a ratio witness is 16,000,000,112. Version 1.0.0 reported the latter as the overall maximum. The numerical script now records and checks both. The theorem, its constants and the 24 original mathematical modules are unchanged.

Four additional source files give six audited results. The explicit construction reuses parts of the original proof with stronger statements specifying the density.

| File | Result |
|---|---|
| [ListCheck.lean](ListCheck.lean) | Rate.checkList proves the ceiling and divisibility rule at every positive rank. |
| [Explicit.lean](Explicit.lean) | Rate.explicitEven, Rate.explicitOdd and Rate.explicitFirst identify the witness with the prescribed smooth profile on the unit interval. |
| [Contrast.lean](Contrast.lean) | Rate.contrastCheck proves the endpoint and midpoint extrema and the exact contrast ratio. |
| [Squared.lean](Squared.lean) | Rate.squaredCheck compares the two suprema for frequencies and squared frequencies. |

[Zenodo version series](https://doi.org/10.5281/zenodo.25705434) · [Previous release](https://github.com/serabing-hash/chatgpt/tree/54d84060b7d6ea158a782ab22bee35240908a9ec/smooth-string-rates)

## Reproduce

Use Linux with Bash, GNU coreutils, Lean 4.19.0 and mathlib v4.19.0. With elan, Git and network access for the dependencies, run from this directory in a clean checkout:

~~~sh
sha256sum -c MANIFEST.sha256
bash replay.sh
python3 -m pip install python-flint==0.9.0
python3 -B enclosures.py > observed.txt
diff -u logs/arb.txt observed.txt
~~~

If Lean and the matching compiled mathlib dependencies are already on PATH and LEAN_PATH respectively, use the following instead of the second command. This is the route used in the recorded run.

~~~sh
RATE_MATHLIB_READY=1 bash replay.sh
~~~

The shell script compiles from sources in a fresh temporary directory, prints the assumptions of 28 results, runs a Lean kernel replay, and checks that a deliberately altered statement breaks its proof. An error about Mutation.lean is expected only at the final negative control. The exit code must be zero and all three PASS markers must be present. See [the audit guide](AUDIT_README.md) for scope and failure criteria.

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
