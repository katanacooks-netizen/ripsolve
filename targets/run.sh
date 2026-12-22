#!/bin/sh
# targets/run.sh: every true statement must be proved and every false one refused with inputs. Set Z3 to the solver.
cd "$(dirname "$0")/.."; bad=0; mkdir -p .state; exec 9>.state/suite.lock; flock -n 9 || { echo "another run is active"; exit 1; }
for f in targets/*.lean targets/rows/*.lean; do o=$(target/release/ripsolve prove $f) || { bad=1; echo "FAILED $f"; }; echo "$o" | grep -E "^(ok|gap|false)" | cut -c1-120; done
for f in targets/false/*.lean; do o=$(target/release/ripsolve prove $f .state/x.lean); echo "$o" | grep -q "^false" && echo "refused $f" || { bad=1; echo "NOT REFUSED $f"; }; done
exit $bad
