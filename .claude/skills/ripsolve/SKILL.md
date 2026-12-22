---
name: ripsolve
description: Prove Lean 4 theorems in a percolator-lean checkout without writing the proof. Use it (1) for statements about 64-bit and natural-number arithmetic (fees, shares, rounding, payouts, caps, overflow, `Scalar` computations), before trying `omega`, `grind`, `simp` or a hand-written proof; (2) for a whole operation of a program, to state and prove exactly when it succeeds and which account fields it then writes (`ExitStepIff`); (3) to check whether such a statement is false.
---

# ripsolve

You write the statement and end it with `by ripsolve`. The tool finds the proof, Lean checks it. If the statement is false, you get inputs that break it. **Never write or edit the proof yourself.**

    .claude/skills/ripsolve/prove.sh setup                          # once per clone: Linux with systemd, cargo, python3, elan with Lean 4.36.0
    .claude/skills/ripsolve/prove.sh PROJECT FILE.lean [OUT.lean]   # default output: FILE.proved.lean

`PROJECT` is a percolator-lean checkout where the modules that `FILE` imports are already built with `lake build`. Nothing in it is changed. The first run against a project takes up to a minute longer. If the project's helper module is missing, the script says what to copy; if it is older, the output brings along the lemmas it lacks, in `namespace Helper`.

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

**A whole operation** (when it succeeds, what it writes) has its own form: read `OPERATIONS.md` next to this file first. Same command.

## Order of work

1. **The statement is given:** run the command first, before reading anything: not the program, not this folder. Copy the statements into a file, end each with `by ripsolve`, import the helper, and run, all in one call.
2. **Only if the answer is `false`, `gap` or `invalid`,** read the definitions that the answer names.
3. **The statement is not written yet:** read just the definition it is about, write the statement, and go to 1.

## Read the answer

One answer per theorem. The output file is written only if all of them are `ok` (exit code 0).

| Answer | What to do |
|---|---|
| `ok NAME` | Done: Lean accepted it with the three standard axioms, and percolator-lean's hygiene audit passes. Do not compile, read or edit the output again. |
| `false NAME: PART at x = …` | Check the inputs against the code. Either the statement lacks a condition that the program really enforces, or you found a bug. **Report a bug; do not hide it behind a new hypothesis.** |
| `gap NAME: PART` | Neither proved nor refuted. Read `GAPS.md` next to this file. |
| `invalid statement …` | Fix the type or name error on that line. |
| `… UNSUPPORTED …` | Nothing was judged. Restate it as arithmetic or move it to another file. |

## Write statements that are worth proving

- **Name the program's own definitions** (`claimCompute`). A formula copied into the statement proves nothing about the program.
- Add a hypothesis only if the program guarantees it. After `ok`, `prove.sh PROJECT needed FILE.lean` tells which hypotheses named `h…` can be dropped; drop them.
- State results over `.toNat`, so that wrap-around at 2^64 cannot make a claim true by accident.
- Signed amounts (`Int`) and sums over a list of any length, `(ps.map fun p => …).sum`, work: one changed element as `before ++ p :: after`. Example: `targets/OpenPositions.lean`.
- One plain-English sentence above each theorem. A human reviews the statement, never the proof. Do not weaken it just to get `ok`.
- **Any number of operations, in any order:** state one step as an `inductive Step`, prove what each step keeps `by ripsolve`, and lift it with `Ripsolve.Flat.Runs.keep` (`ratio_trans` for value per share). Example: `targets/rows/InsNav.lean`.
