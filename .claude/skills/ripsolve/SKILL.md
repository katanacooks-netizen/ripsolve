---
name: ripsolve
description: Prove Lean 4 theorems about 64-bit and natural-number arithmetic (fees, shares, rounding, payouts, caps, overflow, percolator-lean and lean-svm `Scalar` computations) without writing the proof. Use it when a theorem in a percolator-lean checkout says something about what a computation returns or how large it is, before trying `omega`, `grind`, `simp` or a hand-written proof, and to check whether such a statement is false.
---

# ripsolve

You write the statement and end it with `by ripsolve`. The tool finds the proof with sample runs and z3, writes it out as a Lean script, and Lean checks it. If the statement is false, you get inputs that break it. **Never write or edit the proof yourself.**

## Run

Once per clone (needs Linux with systemd, cargo, python3 and elan with Lean 4.36.0):

    .claude/skills/ripsolve/prove.sh setup

Then:

    .claude/skills/ripsolve/prove.sh PROJECT FILE.lean [OUT.lean]

`PROJECT` is a percolator-lean checkout where the modules that `FILE` imports are already built with `lake build`. The default output is `FILE.proved.lean`. If the helper module `Percolator/Verify/Ripsolve.lean` is missing or older there and the proof needs a newer one, the script writes nothing and says what to copy. That is not a gap: do as it says and run again.

`FILE.lean` holds one or more theorems:

```lean
import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.ClaimHaircut
open Percolator.Core.Impl
/-- A resolved winner is never paid more than they won. -/
theorem claim_pays_at_most_pnl {lb posPnl num den pool totPnl dRes dCap cap slot pool' dRes' cap' dCap' totPnl' : UInt64}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, totPnl, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', totPnl'))
    (hnd : num ≤ den) : cap'.toNat - cap.toNat ≤ posPnl.toNat := by ripsolve
end Percolator.Verify.ClaimHaircut
```

## Order of work

1. **The statement is given:** run the command first, before reading anything: not the program, not this folder, not `prove.sh`. Copy the statements into a file, end each with `by ripsolve`, add the import of the helper, and run, all in one call. A person or a script can do this without a model.
2. **Only then, and only if the answer is `false`, `gap` or `invalid`,** read the definitions that the answer names.
3. **The statement is not written yet:** read just the definition it is about, write the statement, and go to 1.

## Read the answer

There is one line per theorem. The output file is written only if all of them are `ok` (exit code 0).

| Answer | Meaning | What to do |
|---|---|---|
| `ok NAME` | Proved. Lean accepted it with the three standard axioms, and percolator-lean's hygiene audit passes. | Done. The output file has your statements and complete proofs; do not compile, read or edit it again. |
| `false NAME: PART at x = …` | `PART` fails for these inputs. | Check the inputs against the code. Either the statement lacks a condition that the program really enforces, or you found a bug. **Report a bug; do not hide it behind a new hypothesis.** |
| `gap NAME: PART` | Neither proved nor refuted. It names the part that is missing and, when it can, one fact that would be enough. | See below. |
| `invalid statement …` | Lean rejects the statement itself. | Fix the type or name error on that line. |
| `… UNSUPPORTED …` | The statement uses something that the tool cannot read; nothing in the file was judged. | Restate it as arithmetic or move it to another file. |

On a gap, try in this order, at most three times:
1. The answer may say `prove this first: FACT`. State that fact as its own theorem above, also `by ripsolve`, written with the program's definitions, and add it as a hypothesis of the main statement. Theorems that were `ok` are kept and cost no time again. When both are `ok`, one line that applies them gives the original statement.
2. Split the statement so that each theorem has one claim.
3. Stop and report the gap line. Do not switch to a long hand-written proof without saying so.

## Write statements that are worth proving

- **Name the program's own definitions** (`claimCompute`, `insDepositMintNat`). A formula copied into the statement proves nothing about the program.
- Add a hypothesis only if the program guarantees it. When the proof is `ok`, `prove.sh PROJECT needed FILE.lean` tells which hypotheses named `h…` can be dropped; drop them.
- State results over `.toNat`, so that wrap-around at 2^64 cannot make a claim true by accident.
- One plain-English sentence above each theorem. A human reviews the statement, never the proof.
- Do not weaken a statement just to get `ok`.

## What it can and cannot do

- **Can:** `UInt64`, `UInt8`, `Bool` and `Nat` with `+ - * / %`, min, max, comparisons, if-then-else, `∧ ∨ ¬ → ↔`, lean-svm `Scalar` computations (`.eval = .ok …`), products and rounded division.
- **Any number of operations, in any order:** define one operation as `inductive Step : State → State → Prop`, using the program's own formulas. Prove what each operation keeps `by ripsolve`, then lift it with `Ripsolve.Flat.Runs.keep` (and `ratio_trans` for value per share). `targets/rows/InsNav.lean` is a complete example.
- **Cannot:** find the induction itself, sums over lists, statements about account bytes or whole transactions, `∃`. It multiplies known inequalities together by itself, up to small degrees. When a rounded quotient sits inside another one, it may still report a gap; bounding the inner quotient in a theorem of its own usually closes it.
- Typical time is 3 to 15 seconds, and one to two minutes for a large computation. Runs can go side by side, also on the same file with a different `OUT`; put related theorems in one file.

The other commands (`ripsolve PROGRAM feed …`) search for invariants over hand-copied rules in `programs/*.lp`. They are experimental and their answers are not Lean proofs.
