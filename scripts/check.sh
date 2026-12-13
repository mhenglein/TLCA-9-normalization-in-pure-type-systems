#!/bin/bash
# Run from any directory. Only this project holds the build and download caches.
set -euo pipefail
source "$(dirname "$0")/env.sh"
lean --version
[[ "$(lean --githash)" == 5045d0056413266e57c625dcd7c365b10e377c52 ]] || {
    echo "Expected the official Lean v4.34.1 toolchain." >&2
    exit 1
}
python3 "$root/scripts/sources.py" "$@"
python3 "$root/scripts/fetch.py"
if [[ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get Mathlib
fi
lake build TLCA9
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
python3 "$root/scripts/axioms.py"
roots=()
while IFS= read -r n; do roots+=("$n"); done < "$root/scripts/roots.txt"
lean --run ../scripts/Replay.lean TLCA9 "${roots[@]}"
bash "$root/scripts/standalone.sh"
