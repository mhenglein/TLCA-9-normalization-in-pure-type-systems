"""Fetch exact shallow, detached source checkouts for an empty project."""
import concurrent.futures
import json
from pathlib import Path
import subprocess

base = Path(__file__).resolve().parent.parent / 'formal'

def checkout(p):
    target = base / '.lake/packages' / p['name']
    def git(*args):
        return subprocess.check_output(['git', '-C', str(target), *args], text=True).strip()
    if not target.exists():
        target.mkdir(parents=True)
        git('init', '-q')
        git('remote', 'add', 'origin', p['url'])
        git('fetch', '-q', '--depth=1', 'origin', p['rev'])
        git('checkout', '-q', '--detach', 'FETCH_HEAD')
    if (not (target / '.git').is_dir() or git('rev-parse', 'HEAD') != p['rev']
            or git('status', '--porcelain', '--untracked-files=no')):
        raise SystemExit(f'Check local dependency {target}. Expected a clean {p["rev"]}.')
    print(p['name'], p['rev'], flush=True)

if __name__ == '__main__':
    packages = json.loads((base / 'lake-manifest.json').read_text())['packages']
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(checkout, packages))
