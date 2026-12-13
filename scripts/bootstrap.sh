#!/bin/bash
# Optional installation for Apple silicon macOS and x86-64 Linux.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
mkdir -p .work/tmp
export TMPDIR="$root/.work/tmp"
version=4.34.1
if [[ ! -x .work/lean/bin/lean ]]; then
    case "$(uname -s)-$(uname -m)" in
        Darwin-arm64)
            target=darwin_aarch64
            sha=65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866
            ;;
        Linux-x86_64)
            target=linux
            sha=47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4
            ;;
        *)
            echo "Use Lean $version on PATH for this platform." >&2
            exit 1
            ;;
    esac
    if [[ ! -f .work/lean.tar.zst ]]; then
        curl -fSL --retry 3 -o .work/lean.tar.zst.part \
          "https://github.com/leanprover/lean4/releases/download/v$version/lean-$version-$target.tar.zst"
        mv .work/lean.tar.zst.part .work/lean.tar.zst
    fi
    printf '%s  %s\n' "$sha" .work/lean.tar.zst | shasum -a 256 -c -
    mkdir .work/lean
    tar -xf .work/lean.tar.zst -C .work/lean --strip-components=1
fi
.work/lean/bin/lean --version
[[ "$(.work/lean/bin/lean --githash)" == 5045d0056413266e57c625dcd7c365b10e377c52 ]]
