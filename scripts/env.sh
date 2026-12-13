# Source from bash. Keep downloads and build output below this project.
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
mkdir -p "$root/.work/tmp"
export TMPDIR="$root/.work/tmp" XDG_CACHE_HOME="$root/.work/cache"
export MATHLIB_CACHE_DIR="$root/.work/cache/mathlib" LAKE_HOME="$root/.work/lake"
if [[ -x "$root/.work/lean/bin/lean" ]]; then
    export PATH="$root/.work/lean/bin:$PATH"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
cd "$root/formal"
