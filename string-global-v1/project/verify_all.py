"""Reproduce all component proofs offline. Run from an extracted, clean tree."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

root = Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
    raise RuntimeError("Python assertions must be enabled")
if sys.argv[1:] not in ([], ['--current'], ['--logs']):
    raise SystemExit("python -B verify_all.py [--current | --logs]")
env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
           PYTHONDONTWRITEBYTECODE="1")


def integrity():
    listed = set()
    for line in (root / 'MANIFEST.sha256').read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        pt = (root / name).resolve()
        assert pt.is_relative_to(root) and pt not in listed
        assert hashlib.sha256(pt.read_bytes()).hexdigest() == digest, name
        listed.add(pt)
    for p in root.rglob('*'):
        if p.is_file() and p.suffix in {'.py', '.cpp', '.json', '.txt', '.log', '.md', '.zip'}:
            assert p.resolve() in listed, p
    print('PASS manifest', len(listed), flush=True)


def logcheck():
    markers = {'link.log':'PASS zero-contrast matching',
               'low27/dual.log':'PASS closed D intervals 160 distance intervals 81270',
               'low27/simplex_interval.log':'PASS uniform global comparison',
               'tubes/run.log':'PASS continuous five-level reference',
               'envelope/run.log':'PASS all requested cells',
               'envelope/gap.log':'PASS every cell',
               'endpoint.log':'PASS fresh internal replay including prior proofs'}
    for filename, mark in markers.items():
        assert mark in (root / filename).read_text(), filename
    data = (root / 'envelope/run.log').read_text()
    counts = re.findall(r'cell (\d+) lambda .*? checked (\d+) last pad', data)
    assert sorted(int(i) for i, _ in counts) == list(range(30))
    assert sum(int(n) for _, n in counts) == 271573394
    print('PASS archived markers and visit total. No numerical replay in --logs mode.', flush=True)


def run(cwd, script, *args):
    print('Running', cwd.name, script, *args, flush=True)
    subprocess.run([sys.executable, '-B', script, *args], cwd=cwd, env=env, check=True)


def endpoint():
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td).resolve()
        with zipfile.ZipFile(root / 'Ising104_20261227_R3_Uniqueness.zip') as z:
            assert z.testzip() is None
            assert all((dst / f).resolve().is_relative_to(dst) for f in z.namelist())
            z.extractall(dst)
        run(dst, 'replay.py', '--full')


if __name__ == '__main__':
    integrity()
    if '--logs' in sys.argv:
        logcheck()
        raise SystemExit(0)
    run(root, 'link.py')
    run(root / 'low27', 'dual.py')
    run(root / 'low27', 'simplex_interval.py')
    run(root / 'tubes', 'verify.py', '3')
    run(root / 'envelope', 'bound.py', '4')
    run(root / 'envelope', 'gap.py')
    print('PASS new checks', flush=True)
    if '--current' not in sys.argv:
        endpoint()
        print('PASS new and endpoint checks including prior proofs', flush=True)
