# Cubic isolation and spectral coincidences for symmetric vibrating strings

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID](https://orcid.org/0009-0008-7448-514X)  
Preprint v1.0.0 · 28 December 2026 · [CC BY-NC 4.0](LICENSE.md)

[Read the paper](paper/StringIsolation.pdf) · [LaTeX source](paper/StringIsolation.tex) · [Abstract](ZENODO.md) · [Verification log](replay.log)

The half-string has a monotone density between 1 and R. We maximize the infimum of tₙ/(n t₂) over odd indices n ≥ 3. Each tₙ is a frequency on the reflected string with fixed ends. Layer counts refer to one half.

| Result | Scope | Where to check |
|---|---|---|
| Finitely many coincidences for a fixed shape | Any distinct pair of indices, fixed normalized shape with common endpoint plateaus, compact positive contrast interval | Theorem 2.1 and the example in Section 6 |
| Sharp cubic loss | All monotone profiles with H ≤ 10⁻⁷ on the certified interval, including a sharpness construction at its right endpoint | Theorem 3.1 and [cubic](cubic/) |
| Uniform spectral cutoff | Every profile matching or beating the six reference thresholds on the interval can be scored using 74 odd modes through 149 | Theorem 4.1 and [optical](optical/) |
| Finite structure | Maximizers of the full and six-mode problems have constant pieces and possibly nonconstant analytic arcs | Theorem 5.1 |

The interval begins at the exact rational 1.338308974256132096965641875 and ends at the precisely defined curvature event R₃ near 1.4311212175251745. The global comparison with distant profiles before R₃ is open. The zero count in Theorem 2.1 concerns each fixed shape separately.

## Reproduce the checks

On Linux use Python 3.12, GNU C++ with C++17 and 128-bit integer support, and a writable temporary directory that allows loading shared objects. The recorded environment used Python 3.12.16, g++ 14.2.0, python-flint 0.9.0 and NumPy 2.3.5. From this directory run

```sh
sha256sum -c MANIFEST.sha256
python -m pip install -r cubic/requirements.txt
python -B run.py
```

Keep assertions enabled. The checks work offline once the dependencies are installed. The launcher generates predictors from decimal seeds, verifies their enclosures, repeats the event calculation in a second coordinate system, checks the cubic estimates, differentiates the frozen example and compiles the optical verifier in a temporary directory. A nonzero exit code invalidates the replay. No stored output is used as input. Multiprocessing may change the order of lines in the log. Temporary directory names in the sample logs have been shortened.

The frozen example yields a derivative in (0.00940889, 0.00940890). The cubic verifier covers 72 exterior and 72 interior records. The integer optical verifier checks all six parameter regions. The continuous estimates and the proof of finite structure are in the article. Running the code alone does not verify the analytic deductions.

## Build the article

Use a TeX installation with pdfLaTeX, Latin Modern, AMS packages, booktabs, fancyhdr, xcolor, geometry and hyperref. From this directory run

```sh
cd paper
pdflatex -halt-on-error StringIsolation.tex
pdflatex -halt-on-error StringIsolation.tex
pdflatex -halt-on-error StringIsolation.tex
```

The PDF metadata may change upon rebuilding. The manifest describes the distributed files before compilation. The v1.0.0 source directory is [string-isolation-v1](https://github.com/serabing-hash/chatgpt/tree/main/string-isolation-v1).
