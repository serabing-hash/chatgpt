# Prime resonance and short layers in weighted Ising chains

Jongmin Choi, Independent Researcher, Seoul, Korea  
ORCID [0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)  
Version 1.0.0, 22 December 2026

Reproduction files for the preprint on structural obstructions to the normalized Riemann xi transform. These computations test finite identities and illustrative examples. They do not certify an asymptotic theorem, resolve the unrestricted approximation problem or establish the Riemann hypothesis.

## Quick start

On Linux or macOS, open a shell in this directory. On Windows use the Python executable in the virtual environment's Scripts folder.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python replay.py
```

The reference run used Python 3.12.16 and mpmath 1.3.0. With mpmath installed, reproduction is offline. Use normal Python mode without -O. No random choices, personal data, credentials or external data files are needed. The expected last line is

```text
PASS: file integrity and five finite comparisons. No asymptotic claim tested.
```

To inspect the output, run `python checks.py > observed.json`. Compare with expected.json. The replay checks the listed files by SHA-256, then compares the rounded output, allowing relative error 1e-8 only on the three printed stress-test diagnostics. It checks rational outputs exactly. Checksums test integrity, not authorship.

## What is measured

| Function | Input | Comparison |
|---|---|---|
| insertions | six jumps and 82 complex arguments | numerical differentiation versus the two partial-transfer identities at 90 decimal digits |
| grid | nine rational reflection ratios | all 256 paths versus nine polynomial coefficients in exact arithmetic |
| stress | 96 large real jumps with weak insertions, four complex arguments | exact ratio recursion versus the degree-four approximation from 48 samples on a circle of radius two |
| first_modes | three gaps indexed by 3, 5 and 11 | one-variable restrictions of the transfer polynomial with 256 roots of unity versus the predicted first cosine coefficients |
| ratios | five primes, squarefree products at most 100 | exact prime diagonals and reduced-ratio bounds for the discrete normalized polynomial |

The circle computation includes discretization error. Its reported residual is not a rigorous Taylor-tail enclosure. The prime-mode test uses restrictions to individual coordinate axes. It does not sample the zeta function. The arithmetic test is a finite model with rational weights. The script uses 90 decimal digits so that the hyperbolic tangents of the largest real jumps remain distinguishable from one.

## Paper and licensing

The paper compiles separately using pdfLaTeX. References are embedded in the TeX. See the accompanying distribution guide for the complete build. All original content, including the scripts, is released under [CC BY-NC 4.0](LICENSE.md).
