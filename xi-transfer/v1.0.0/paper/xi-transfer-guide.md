# Prime resonance and short layers in weighted Ising chains

Jongmin Choi · Independent Researcher, Seoul, Korea  
[ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X) · 24ping@naver.com  
Preprint v1.0.0 · 22 December 2026

## Contents and scope

- `xi-transfer.pdf` is the 20-page paper.
- `xi-transfer.tex` is the complete source, including all six references.
- `xi-transfer-artifacts.zip` contains the seven files at the [pinned GitHub revision](https://github.com/serabing-hash/chatgpt/tree/f1b6940a348e2c02251daced25f96e2fc3c17ec8/xi-transfer/v1.0.0).
- `xi-transfer-review.md` gives a proof map and checks for a referee.
- `SHA256SUMS.txt` lists checksums for the paper, the source, both guides and the replication archive.

Theorem 2.2 requires the selections of Definition 2.1. Theorem 10.1 gives a concrete application. The unrestricted approximation problem remains open.

## Verify the distribution

From the directory containing the five files and the checksum list, use `sha256sum -c SHA256SUMS.txt` on Linux or `shasum -a 256 -c SHA256SUMS.txt` on macOS. On Windows use `Get-FileHash -Algorithm SHA256` and compare each result. Verify before rebuilding. Copy the TeX source to a separate directory for compilation.

## Reproduce Table 1

Python 3.12.16 and mpmath 1.3.0 were used. From the distribution directory run the following commands on Linux or macOS.

```sh
python3 -m zipfile -e xi-transfer-artifacts.zip replication
cd replication
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python replay.py
.venv/bin/python checks.py > observed.json
```

For Windows PowerShell, use the following commands.

```powershell
py -3.12 -m zipfile -e xi-transfer-artifacts.zip replication
Set-Location replication
py -3.12 -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe replay.py
.\.venv\Scripts\python.exe checks.py | Out-File -Encoding utf8 observed.json
```

The last command is optional. To run from the pinned Git revision, start in the directory with `replay.py` and skip extraction. Preserve the original line endings when downloading individual files. If a Git checkout converts line endings, use the archive. The scripts require no network after installation. Use normal Python mode with assertions enabled. The expected message is

```text
PASS: file integrity and five finite comparisons. No asymptotic claim tested.
```

The three printed stress diagnostics have a relative replay tolerance of 1e-8. Other fields are compared as stored, including rounded strings and rational values. See the archive's README.md for inputs, quadrature and interpretation. A checksum mismatch indicates a changed file. A numerical mismatch calls for comparison with expected.json using the pinned dependency.

## Compile the manuscript

Use pdfLaTeX with Latin Modern and the packages listed in the preamble. A full TeX Live installation suffices. Run in a separate directory containing only a copy of the source.

```sh
pdflatex -file-line-error -interaction=nonstopmode -halt-on-error xi-transfer.tex
pdflatex -file-line-error -interaction=nonstopmode -halt-on-error xi-transfer.tex
pdflatex -file-line-error -interaction=nonstopmode -halt-on-error xi-transfer.tex
```

No BibTeX, external figures, shell escape or Python step is required. The reference build used pdfTeX 1.40.26, SOURCE_DATE_EPOCH=1797897600 and FORCE_SOURCE_DATE=1. Check the last log for unresolved references, missing characters and box warnings. Dates, font files, engine versions and package versions can affect the PDF checksum.

## Rights

Copyright © 2026 Jongmin Choi. The paper, original documentation, code and data are licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). Please give attribution and indicate changes. External dependencies and cited works retain their own terms.
