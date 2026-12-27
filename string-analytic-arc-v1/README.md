# An analytic density interval and the failure of six-layer optimality in a vibrating string

Jongmin Choi · 28 December 2026 · Preprint v1.0.0 · [CC BY-NC 4.0](LICENSE.md)

[Read the paper](paper/StringArc.pdf) · [LaTeX](paper/StringArc.tex) · [Exact witness](witness.json) · [Lean](Explicit104.lean) · [Verification archive](verification.tar.xz) · [Audit](AUDIT_README.md)

On the certified right interval of width 10⁻²⁹⁹ every maximizer has a real analytic, strictly decreasing density segment bounded by jumps. A finite step constraint always loses. At the specified rational contrast the two explicit continuous competitors beat the best six-layer score by more than 2.0445 × 10⁻¹⁵⁰⁷. Every layer count refers to one half of the string. The bracket describes those competitors, and the width derivative describes the restricted solution. See Theorems 1.1 and 1.2 for the precise scope.

## Reproduction

The archival ZIP includes this folder and the pinned [first-transition supplement](https://github.com/serabing-hash/chatgpt/tree/69334d1c899ffc66acefb005aafa1ac84d7b7f90/string-first-v1) as siblings. The GitHub tree already has this layout. Commands below start in string-analytic-arc-v1. Keep both directories for the complete run.

```sh
sha256sum -c SHA256SUMS
tar -xJf verification.tar.xz
python -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python -B verification/run.py --part all
```

For a quicker first pass, the following command runs the current work alone. This includes reverse shooting, witness validation, the uniform restricted branch and corrupted-input tests.

```sh
python -B verification/run.py --part new
```

The other selectors are `prior` for the earlier results and `cross` for the event identification and supplementary directed checks. To use another location, append `--ft /path/to/string-first-v1`. The release was tested in separate parts. Verification uses Python 3.12.16, python-flint 0.9.0 and the pinned packages, Bash, GNU tar, xz, GNU coreutils, GNU C++17 (tested with g++ 14.2), signed 128-bit integers, a writable executable temporary directory and Linux x86-64. The complete and cross-check runs require AVX-512F for directed rounding. Leave assertions enabled. Use ordinary IEEE binary64 round-to-nearest and avoid fast-math, reassociation or additional floating-point contraction. No external service is required after dependency installation. Retain the final line for the requested numerical scope. Failures and incomplete runs must be investigated before relying on any conclusion.

## Other checks

The root witness and Lean source are exact copies of the files under verification/new. Compare them after extraction. Read the integers in witness.json as arbitrary-precision integers. The contrast denominator is 10³⁰⁰ and all array denominators are 10¹⁵⁶⁰. A JavaScript floating-point JSON reader will lose information.

```sh
cmp witness.json verification/new/six/witness.json
cmp Explicit104.lean verification/new/Explicit104.lean
cd paper
pdflatex -halt-on-error StringArc.tex
pdflatex -halt-on-error StringArc.tex
```

For the optional formal checks, use a Lean 4.19.0 project with Mathlib v4.19.0 and its dependencies installed. From that project run `lake env lean /absolute/path/to/Explicit104.lean`. Compare the axiom reports with verification/logs/lean.log. The file formalizes selected implications and exact comparisons. The interval enclosures, ODE analysis and spectral assumptions are supplied separately.
