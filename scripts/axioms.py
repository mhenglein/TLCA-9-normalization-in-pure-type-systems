"""Collect actual per-theorem Lean reports and reject any difference from the reviewed list."""
from pathlib import Path
import subprocess
import re
import sys

base = Path(__file__).resolve().parent.parent
roots = (base/'scripts/roots.txt').read_text().splitlines()
commands = "import TLCA9\n" + "".join(f"#print axioms {n}\n" for n in roots)
result = subprocess.run(['lean','--stdin'],cwd=base/'formal',text=True,input=commands,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
if result.returncode:
    raise SystemExit(result.stdout)
report = {}
for line in result.stdout.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if not m:
        raise SystemExit('Unexpected Lean output: ' + line)
    report[m[1]] = sorted(m[2].split(', ')) if m[2] else []
if list(report) != roots or len(report) != len(set(roots)):
    raise SystemExit('Missing, duplicate or out-of-order axiom checks')
for k, v in report.items():
    if not set(v) <= {'Classical.choice', 'propext','Quot.sound'}:
        raise SystemExit(f'Unexpected axioms for {k}: {v}')
text = ''.join(n+'\t'+', '.join(report[n])+'\n' for n in roots)
print(text, end='')
if sys.argv[1:] != ['--inspect'] and text != (base/'results/axioms.tsv').read_text():
    raise SystemExit('Axiom set changed. Review the actual output for each theorem.')
