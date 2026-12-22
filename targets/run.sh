#!/bin/sh
# targets/run.sh NAME..: generate gen/NAME.lean from targets/NAME.lean and let Lean check it
cd "$(dirname "$0")/.."; export Z3=${Z3:-/home/ubuntu/build-tree/leafprover/.venv/bin/z3}
for t in "$@"; do echo "=== $t"; if target/release/ripsolve prove targets/$t.lean .state/$(basename $t).lean; then cp .state/$(basename $t).lean gen/ && N=${N:-20} sh lean/gen.sh gen/$(basename $t).lean; fi; done
