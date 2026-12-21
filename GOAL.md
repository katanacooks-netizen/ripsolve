# Purpose (owner)

**ripsolve exists to help Sonnet bridge the promise to the code.** The audit surface is the code and the promises.
Everything between them is found by Sonnet + ripsolve and checked by Lean. Judge every feature by whether it shortens that bridge.
(Mutation testing of promises is a later extra.)

# Requirements on the Lean result (owner)

1. A promise is an INPUT written in Lean: a short readable `def Foo : Prop` in the style of upstream's Audit files, with named fields
   (`(Market.readBytes a.data).status = STATUS_ACTIVE`), no masks, word offsets or raw constants. The final generated theorem is exactly
   `theorem foo : Foo`, with Foo unchanged. A reviewer reads Foo and the definitions it uses, nothing else.
2. Generated word-level statements are internal lemmas. The bridge from words to named fields is once-only library.
3. Target for Op 14: upstream's own `StartWindDownPermissionless` and `StartWindDownRejectsFresh`, word for word.
4. The solver-side promise may stay in the spec language. The Lean proof of `Foo` is the evidence that both agree: an unfaithful
   translation must fail in Lean, not pass silently.
5. Promises are about the Lean program. Lean to bytes is certified separately, later. (A checked link from the compiler IR to the
   bytes is parked on branch `ir-link`.)

# Goal to beat

## Baseline

Source: the owner's transcripts, upstream insurance proofs, 5 runs, Dec 20-21.

| | |
|---|---|
| Turns | 3,860 |
| New input | 17.56M |
| Output | 5.53M |
| Fresh tokens (new input + output) | 23.09M |
| Cache reads | 998.4M |
| Total | about 1.02B |

`Percolator/Insurance/Proofs` went from 0 to about 30,000 lines in that window (checked in git).
Not included: 100-200M tokens of earlier scaffolding.

The owner's own ESTIMATE for repeating it with the improved harness is 150-250M total.
**That estimate, not the 1.02B, is the number to beat.**

## WIN = all three

1. The same promises: the non-NV defs in `InsurancePromises`, `Audit/InsuranceCpi.lean` and `CrossAudit.lean`,
   each at least as strong, with non-vacuity witnesses.
2. Accepted by Lean about the REAL handlers: no `sorry`, no new axioms.
3. At most 15M total tokens, cache reads included (10x under the low end of the estimate), and at most 0.5M output tokens.

Partial credit is reported as promises closed out of the total, never as a win.

## Accounting

- Count every guesser and proving token, failed attempts included.
- Report turns, new input, cache reads and output separately.
- Report the cost of building ripsolve itself on its own line, since it is paid once.
- Results on a hand-copied rule are labelled **COPY** and never compared with the baseline as if equal: the baseline
  covers the real handler, account serialization, CPI and the real Core.
- The comparison arm for any later token measurement is a model WITH the owner's token-saving harness
  (`flash_harness_v2.py` pack/build and `lean_dag_dump.py`), not a bare model.

## Design rule

The user of ripsolve gives code + a promise, and the model only ever feeds constraints. It never writes Lean, never
edits proof files, never sees compiler errors or sorries.

1. Rules are generated from the Lean program (the hand copy is a temporary stand-in).
2. The Lean proof is GENERATED from the accepted invariants and solver results, from fixed templates per question type
   (op preserves invariant; invariant implies promise; init). If the generated proof fails in Lean, that is a ripsolve
   bug, reported as such, never handed to the model to repair.
3. Any line a human or model had to write by hand in Lean is counted, per op and once-only separately. The target is
   zero per op; once-only library lemmas are fine.
4. For each question type we say which Lean tactic or certificate closes it, and list the types we cannot generate yet.
