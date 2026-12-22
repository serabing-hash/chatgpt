"""Run deterministic calculations in a clean Python process and compare results."""
import sys,json,subprocess
from pathlib import Path
from hashlib import sha256
from decimal import Decimal
p=Path(__file__).resolve().parent
for line in (p/'SHA256SUMS').read_text().splitlines():
    hexd,name=line.split('  ',1)
    if sha256((p/name).read_bytes()).hexdigest()!=hexd:
        raise SystemExit('Checksum mismatch in '+name)
expected=json.loads((p/'expected.json').read_text())
actual=json.loads(subprocess.check_output([sys.executable,str(p/'checks.py')],cwd=p))
for k,v in expected['stress'].items():
    if isinstance(v,str):
        a=Decimal(actual['stress'][k])
        if abs(Decimal(v)-a)>abs(Decimal(v))*Decimal('1e-8'):
            raise SystemExit('Numerical mismatch in '+k)
        actual['stress'][k]=v
if expected!=actual:
    raise SystemExit('Output differs from expected.json')
print('PASS: file integrity and five finite comparisons. No asymptotic claim tested.')
