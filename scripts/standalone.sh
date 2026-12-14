#!/bin/bash
# Fresh build from local Init-only sources, without Lake, Mathlib or OpenAI.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --finishes ]]; then
    echo "Usage: bash scripts/standalone.sh [--finishes]" >&2
    exit 2
fi
source "$(dirname "$0")/env.sh"
[[ "$(lean --githash)" == 5045d0056413266e57c625dcd7c365b10e377c52 ]]
build=$(mktemp -d "$root/.work/tmp/standalone.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
mkdir -p "$build/TLCA9"
build_module() {
    local name=$1
    lean -DautoImplicit=false -o "$build/TLCA9/$name.olean" "TLCA9/$name.lean"
    echo "built TLCA9.$name"
}

# Check the exact-length proof before any other local module is available.
build_module Statement
build_module Inputs
lean --run ../scripts/Replay.lean TLCA9.Inputs TLCA9.input_finishes_iff
if [[ ${1:-} == --finishes ]]; then exit 0; fi

for name in Examples Shape Bounds Dynamics Worked Restrictions Notation; do
    build_module "$name"
done
leanchecker -v --fresh TLCA9.Notation
echo "Stock leanchecker fresh replay passed."
