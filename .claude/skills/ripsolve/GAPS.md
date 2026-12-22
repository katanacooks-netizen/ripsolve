# After a `gap`

The line names the part that is missing and often the product or quotient it lacks a fact about. Try in this order, at most three times:

1. The answer may say `prove this first: FACT`. State that fact as its own theorem above, also `by ripsolve`, written with the program's definitions, and add it as a hypothesis of the main statement. Theorems that were `ok` are kept and cost no time again. When both are `ok`, one line that applies them gives the original statement.
2. Split the statement so that each theorem has one claim.
3. Stop and report the gap line. Do not switch to a long hand-written proof without saying so.

**Can:** `UInt64`, `UInt8`, `Bool` and `Nat` with `+ - * / %`, min, max, comparisons, if-then-else, `∧ ∨ ¬ → ↔`, lean-svm `Scalar` computations (`.eval = .ok …`), products and rounded division.

**Cannot:** find an induction itself, sums over lists, `∃`. It multiplies known inequalities together by itself, up to small degrees, and takes `if`, `min`, `max` and a divisor that may be 0 case by case: weighted averages, shares of one amount, a deposit withdrawn at once and rounded-up shares need no helper theorem (targets/Shapes.lean, targets/Shares.lean).

Typical time is 3 to 15 seconds, and one to two minutes for a large computation. Runs can go side by side, also in one clone and on the same file (give each its own `OUT`). The theorems of one file are checked together, so put related ones in one file.

The other commands (`ripsolve PROGRAM feed …`) search for invariants over hand-copied rules in `programs/*.lp`. They are experimental and their answers are not Lean proofs.
