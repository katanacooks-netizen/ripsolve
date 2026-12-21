#!/bin/sh
# rows/priv.sh FILE.lean [OUT.olean]   like rows/check.sh, against the private copy (rev 985b2dc), so it also works during a strict build.
# .state/priv = links to lean-lib (never written through) + the few upstream modules compiled here from their 985b2dc source.
cd "$(dirname "$0")/.." && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH" LEAN_PATH="$PWD/.state/priv"
[ -n "$2" ] && [ -L ".state/priv/$2" ] && { echo "refusing to write through a link into lean-lib"; exit 1; }
out=$(systemd-run --user --scope -q -p MemoryMax=16G timeout ${T:-600} nice lean -j2 ${2:+-o .state/priv/$2} "$1" 2>&1); rc=$?
echo "$out" | cut -c1-${W:-240} | head -${LINES_MAX:-60}
[ $rc = 0 ] && ! echo "$out" | grep -q sorry && echo "ACCEPTED by Lean" || { echo "REJECTED by Lean ($rc)"; exit 1; }
