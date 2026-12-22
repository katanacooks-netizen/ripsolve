# Whole operations (`ExitStepIff`)

The tool reads the compiled handler itself. You write only when the operation succeeds (`Enabled`) and what it then writes (`Effect`).

Start from `steps/OracleAmmOp4.lean` (28 lines) in this repository and keep its shape:

- `Enabled`: the accounts, rights, stored keys and numbers that the op asks for.
- `Effect`: one `put ACCOUNT OFFSET VALUE` for each written 8-byte field, in the program's order. Other widths: `put8`, `put32`, `putKey` (32 bytes), `zeros ACCOUNT OFFSET LENGTH`; a key that the program writes as four words: `[..] ++ putWords ACCOUNT OFFSET KEY`. Examples: `steps/CoreOp5.lean`, `steps/LimitMatcherOp0.lean`.
- Lamports: `(WritesPays Effect Payments)` in place of `(Writes Effect)`, with `Payments x c := [⟨FROM, TO, AMOUNT⟩]`. Closing an account pays out `(x.acct FROM).lamports`; `Enabled` then needs the sum of both balances `< 2 ^ 64`. Example: `steps/GovernanceOp9.lean`.
- `gap … not judged` on `Effect`: list the program's own writes, in its order; the message shows them.
- A program address: `(pda seeds x.pid).isSome = true ∧ pdaKey seeds x.pid = x.key i`, with `seeds := u32ToLeBytes TAG ++ pubkeyToBytes (x.key 0)`; example: `steps/Address.lean`. `pda_eq` says what `pda` is.
- `#read_handler NAME ACCOUNTS op N := MODULE.dispatch`, where `ACCOUNTS` is the number that the handler's `parseStrictN` takes.
- The theorem, with `step_from NAME (by ripsolve)`. A file may hold several operations with shared definitions: `steps/forms/OracleAmm_twoOps.lean`.

Write offsets as the program's constants (`AmmOff.exitRequestSlot`); the answers use the same names. To get the list of written fields, run once with `Effect` as `[]`.

    .claude/skills/ripsolve/prove.sh PROJECT FILE.lean OUT.lean

`PROJECT` needs `Percolator.Audit.ExitStep` and the program's module built. 10 to 20 seconds per operation.

| Answer | What to do |
|---|---|
| `ok NAME` | Lean accepted the statement and one concrete state in which the op succeeds. Do not read or edit the output. |
| `false …: the op REJECTS this state, but Enabled holds` | `Enabled` lacks the printed check of the handler, or the check is a bug: **report a bug, do not copy it silently.** |
| `false …: the op ACCEPTS this state, but Enabled is false` | `Enabled` asks for something that the handler does not check. **If the program should check it, that is a bug: report it.** |
| `false …: … Effect differs at FIELD` | Compare the two printed values with the code. |
| `false …: Effect must list the fields …` | Use the printed list. |
| `gap …` | Neither. A counterexample is always run on the handler first, so `false` is never a guess. |

A `note` after `ok` names helper files that the project must take over from this repository's `lean/` before it can build the output.

`--more` prints the solver's full condition.

Not supported yet: operations that call another program, accounts parsed without `parseStrictN`, written fields that are not 8 bytes, writes that happen only on some paths, offsets computed from the instruction.
