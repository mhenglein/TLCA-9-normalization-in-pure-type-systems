"""Verify the exact family-245 subset, comparator and dependencies."""
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
lock = json.loads((ROOT/'sources/lock.json').read_text())
PIN = '0a7d702ba75db81ba09de7600adeefcd637588c1'
src = ROOT / 'sources/openai'
lean = ROOT / 'formal'
proof = lean / 'OAI/Computability/TypeSystem'

def check(ok, msg):
    if not ok:
        raise SystemExit('FAIL ' + msg)

def verify_file(pair, online=False):
    path, info = pair
    expected = info['sha256']
    local = ROOT / path
    if local.is_file() or path not in {'sources/openai/paper.pdf', 'sources/problem9.html',
                                       'sources/Geuvers1993.pdf'}:
        check(local.is_file() and sha256(local.read_bytes()).hexdigest() == expected, path)
    if online:
        url = f"https://raw.githubusercontent.com/openai/math/{PIN}/{info['path']}"
        raw = subprocess.check_output(['curl','-fsSL','--retry','3','--max-time','120',url])
        check(sha256(raw).hexdigest() == expected, 'upstream ' + path)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--online', action='store_true', help='also re-fetch pinned OpenAI files')
    args = parser.parse_args()
    check(lock['commit'] == PIN, 'unexpected revision')
    for item in lock['primary'].items():
        verify_file(item)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(lambda p: verify_file(p, args.online), lock['openai'].items()))
    local_count = sum((ROOT / name).is_file() for name in lock['openai'])
    count = len(lock['openai']) if args.online else local_count
    print('OpenAI', PIN, count, 'pinned files verified', 'online' if args.online else 'locally')
    challenge = json.loads((src/'TypeSystemNormalization.json').read_text())
    check(challenge == {
        'challenge_module': 'ComparatorChallenges.TypeSystemNormalization',
        'solution_module': 'OAI.Computability.TypeSystem.Normalization',
        'theorem_names': ['OAI.PureTypeSystem.weak_implies_strong'],
        'definition_names': [],
        'permitted_axioms': ['propext','Quot.sound','Classical.choice'],
        'enable_nanoda': False}, 'unexpected comparator configuration')
    check('](../ComparatorChallenges/TypeSystemNormalization.lean)' in (src/'245.md.txt').read_text(),
          'family 245 link')
    chal = (src/'TypeSystemNormalization.lean.txt').read_text()
    basic = (proof/'Basic.lean').read_text()
    solution = (proof/'Normalization.lean').read_text()
    definitions, marker, rest = chal.partition('/-- System-wide weak')
    check(marker and definitions == basic.split('\nnamespace HasType\n',1)[0], 'challenge definitions')
    signature, sep, suffix = rest.partition(' := by\n')
    check(sep and suffix.strip() == 'sorry\n\nend PureTypeSystem\n\nend OAI', 'challenge suffix')
    check((marker + signature + ' :=\n') in solution, 'challenge theorem signature')
    print('Exact challenge definitions and theorem header matched. The placeholder is outside Lean sources.')
    files = {ROOT / s for s in lock['openai'] if s.startswith('formal/OAI/') and s.endswith('.lean')}
    check(len(files) == 33 and files == set((lean/'OAI').rglob('*.lean')), 'source files')
    queue = [challenge['solution_module']]
    reached = set()
    while queue:
        p = lean / (queue.pop().replace('.','/') + '.lean')
        check(p in files, f'unpinned proof import {p}')
        if p in reached:
            continue
        reached.add(p)
        queue.extend(m for m in re.findall(r'^import (\S+)', p.read_text(), re.M) if m != 'Mathlib')
    check(reached == files, 'unreached proof file')
    local = list((lean/'TLCA9').glob('*.lean')) + [lean/'TLCA9.lean']
    for p in [*files, *local]:
        code = p.read_text()
        check(not re.search(r'\b(sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b|^\s*(axiom|opaque)\s',code,re.M), f'proof escape in {p}')
    print('Solution reaches all 33 original modules. No proof placeholders in built sources.')
    oai = json.loads((src/'lake-manifest.json').read_text())
    localdeps = json.loads((lean/'lake-manifest.json').read_text())['packages']
    deps = {p['name']:p for p in oai['packages']}
    check(len(localdeps) == 9 and len(set(p['name'] for p in localdeps)) == 9, 'package count')
    for p in localdeps:
        check(all(p[k] == deps[p['name']][k] for k in ['rev','url']), 'dependency ' + p['name'])
    check((lean/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.34.1', 'Lean')
    print('All 9 dependency revisions and Lean toolchain match the upstream pins.')

if __name__ == '__main__':
    main()
