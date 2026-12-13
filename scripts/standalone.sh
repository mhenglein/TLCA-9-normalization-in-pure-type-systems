#!/bin/bash
# Fresh build from local Init-only sources, without Lake, Mathlib or OpenAI.
set -euo pipefail
source "$(dirname "$0")/env.sh"
[[ "$(lean --githash)" == 5045d0056413266e57c625dcd7c365b10e377c52 ]]
build=$(mktemp -d "$root/.work/tmp/standalone.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
mkdir -p "$build/TLCA9"
for name in Statement Examples Shape Bounds Inputs Dynamics Worked Restrictions Notation; do
    lean -DautoImplicit=false -o "$build/TLCA9/$name.olean" "TLCA9/$name.lean"
    echo "built TLCA9.$name"
done
leanchecker -v --fresh TLCA9.Notation
echo "Stock leanchecker fresh replay passed."
