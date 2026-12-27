# The first global transition beyond five layers in a symmetric vibrating string

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID](https://orcid.org/0009-0008-7448-514X)  
Preprint v1.0.0 · 28 December 2026 · [CC BY-NC 4.0](LICENSE.md)

[Paper](paper/FirstTransition.pdf) · [LaTeX](paper/FirstTransition.tex) · [Abstract](ZENODO.md) · [Verification archive](verification.tar.xz) · [Earlier public supplement](FiveLayerStrings-Reproducibility-v1.0.0.zip) · [Selected replay results](replay.txt) · [Checksums](SHA256SUMS)

## What the theorem says

Take a symmetric fixed-end string with measurable density between 1 and R, nondecreasing from the midpoint to either end. Maximize the infimum of the frequency ratios tₙ/(n t₂) over odd n ≥ 3. Layers are counted on a half-string.

For every 1 < R ≤ R₃ the continued five-layer design is the unique maximizer up to equality almost everywhere. For R₃ < R ≤ R₃ + 10⁻¹³, the optimized six-layer score strictly exceeds the optimized five-layer score. Thus R₃ is the infimum of the strict improvement set. The right-hand result is the restricted-optimum theorem in [Structural Transitions](https://github.com/serabing-hash/chatgpt/tree/811b4bee312f6749a023570665b418e7c9e765c9/string-transitions). The continuation is from [Global uniqueness](https://doi.org/10.5281/zenodo.25685512). The comparison here addresses the open global question in [Cubic isolation](https://doi.org/10.5281/zenodo.25692845).

The exact curvature root is strictly between 1.4311212175251744966839181111379385387187 and 1.4311212175251744966839181111379385387188. At the rounded decimal 1.43112122, a separate six-layer example already beats the five-layer optimum. The theorem does not classify all contrasts to the right.

## Reproduce

Download this directory with **both archives**. Run from its root. A normal 64-bit Linux machine with IEEE binary64 round-to-nearest, a writable executable temporary directory, Python 3.12, GNU C++17 with signed 128-bit integers and the packages in verification/requirements.txt is recommended. The recorded environment used Python 3.12.16 and g++ 14.2. No private data, network calls during verification, commercial optimizers, or proprietary solvers are needed. Package installation may require network access.

~~~sh
sha256sum -c SHA256SUMS
tar -xJf verification.tar.xz
python -m venv .venv
. .venv/bin/activate
python -m pip install -r verification/requirements.txt
python -B verification/run.py --part quick
python -B verification/run.py
~~~

Leave assertions enabled. Do not use Python -O, PYTHONOPTIMIZE, fast-math, or a compiler that reassociates the floating-point operations. Use the activated environment because subprocesses call python. The full replay can take substantial time. It validates the file inventory and runs in temporary copies. Keep the extracted verification folder clean. Direct logs outside that folder. An unsuccessful command, a traceback or a missing final PASS means the selected run has not passed. The default success line is “PASS selected checks: all”. Historical logs may state the larger problem was open at that earlier date.

| Choice for --part | Coverage |
|---|---|
| quick | Hashes, reverse shooting, parameter checks, all 256 presence masks and the earlier 108 descriptions |
| prior | Quick tests, complete nested predecessor driver, independent calculation at the exact rounded decimal |
| core | Quick tests, reconstruction of the branch, full comparison checks for all ranges, and both sets of test profiles |
| last | Quick tests, rebuilt predictors, the two small-distance checks and the last large-distance proof |
| stress | Quick tests and the two finite profile sets with rebuilt predictors |
| all | Prior and core together, the default |
| alternate | Additional signed 128-bit verification of the last comparison with a second order of division, plus diagnostic floating-point transfer samples |
| directed | Additional interval calculations of the matrix comparison with explicitly directed rounding, requiring Linux x86-64 and AVX-512F |

Run the additional independent checks separately, including the six negative controls on disposable copies.

~~~sh
python -B verification/run.py --part alternate
python -B verification/run.py --part directed
python -B controls.py
~~~

The printed counts include both endpoints of closed domains where appropriate and count pairs in different records separately. They are certificate checks, not counts of different physical profiles.

| Program directory | Records | Unordered pairs | Smallest numerator on denominator 200,000,000,000,000 |
|---|---:|---:|---:|
| one | 55 | 50,894,655 | 108,770,943,878 |
| two | 384 | 249,647,966 | 60,924,911,164 |
| three | 350 | 233,373,434 | 3,819,917,942 |
| high | 252 | 66,336,432 | 354,898,182,462 |

## How the checks fit together

- The unchanged earlier ZIP is pinned to SHA-256 86602c4cf87da0bcd6dbb4f001df1668e9f2e589f555a48edb7fe7b91d7acb81. It is also available in the [earlier release](https://github.com/serabing-hash/chatgpt/tree/40b8685a76012ed52edea1e28fb5d2257990f84a/string-global-v1). The driver unpacks it and runs its verify_all.py. The inner string-transitions supplement includes the restricted optimum and its four-site comparison. No prior global comparison on the new interval is assumed.
- The tubes directory constructs 200 predictor blocks from the event data and verifies rank labels, feasibility and contact signs. The prior directory checks the root from the reverse shooting problem and supplies the separate rounded-decimal example.
- The one, two and three directories include detailed proofs and record-by-record integer tests of the first three comparison ranges. The support proof restricts maximizers of the six-test minimum on the final range. It does not restrict arbitrary passing profiles.
- The two bounds on the final range use the same weighted discrepancy A anchored at the third site. The differential comparison in low covers A ≤ .015 with 82,602 and 164,389 accepted cells. Its optional directed replay has 103,046 cells in each run. The ordered comparison in high covers A ≥ .015. The alternate program shares the interval cells and reconstructs the discrete calculation. Two valid reciprocal evaluation orders change twelve record minima without changing the overall minimum or the sign.
- The published chart uses an initial hull containing both outward-rounded entrance endpoints in three and high. Relative to the earlier narrow initialization, six and one individual minima, respectively, change. Compare like settings. The minimum for each full range is unchanged.
- The 1,728 reconstructions in sample and 1,120 generated physical profiles in stress.py are diagnostic. Neither their distribution nor the termination of a numerical optimizer establishes the theorem. The lower bound on the quadratic coefficient is not a uniform spectral score gap.

## Build the article

The article has a single source file. A standard TeX Live installation with the Latin Modern fonts suffices.

~~~sh
cd paper
pdflatex -no-shell-escape -halt-on-error FirstTransition.tex
pdflatex -no-shell-escape -halt-on-error FirstTransition.tex
~~~

The work is a computer-assisted preprint. Checks share some predictor data, libraries and mathematical reductions. They do not constitute peer review or a proof-assistant formalization. See the article for the arithmetic assumptions and disclosure of AI assistance.
