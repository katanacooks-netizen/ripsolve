#!/bin/sh
# lean/gen.sh FILE.lean [OUT.olean]: check against the private library copy (read only); own modules go to $GEN (default .state/gen)
cd "$(dirname "$0")/.." && G="${GEN:-$PWD/.state/gen}" && mkdir -p "$G" && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" LEAN_PATH="$G:${LIB:-$PWD/.state/lib}"
s=$(date +%s.%N)
out=$(systemd-run --user --scope -q -p MemoryMax=16G timeout ${T:-120} nice lean -j2 ${2:+-o ${OUT:-$G/$2}} "$1" 2>&1); rc=$?
echo "$out" | cut -c1-${W:-200} | head -${N:-60}
echo "$1 rc=$rc $(python3 -c "import time;print(round(time.time()-$s,1))")s sorry=$(echo "$out" | grep -c sorry)"
