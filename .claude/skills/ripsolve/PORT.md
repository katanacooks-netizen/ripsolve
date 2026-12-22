# After porting a handler to the DSL: do not write the equivalence proof

    .claude/skills/ripsolve/port.sh PROJECT REV FILE OUT.lean HANDLER..
    # e.g.  port.sh . $(git merge-base HEAD origin/main) Percolator/RewardModule.lean Percolator/Reward/Proofs/RewardDslEq.lean handleStartEpoch handleSettleEpoch

For each handler it proves `HANDLER_eq : HANDLER input = (do <its text at REV>)`, for every input and state. The old text comes from git: **do not
copy it, and do not write `…Ref` definitions.** `lake build` FILE's module first; nothing else has to compile.
The old proofs of the handler go on with `rw [HANDLER_eq]` where they unfolded the handler, and stay as they are otherwise.

| Answer | What to do |
|---|---|
| `same HANDLER` | Done. The theorem is in OUT.lean, as plain Lean, checked with the three standard axioms. Do not read or edit it. |
| `open HANDLER: first difference …` | Read these few lines only. A changed check, field or order: fix the port, unless the change is intended. The same thing written differently: prove that one small step by hand and keep the rest. |
| `open HANDLER: out of time` | Give it more: `T=900 port.sh …`. If that fails too, the port changes how something is stored (such as one word written for a byte), and that step needs a lemma by hand. |

Run it after each handler, not at the end: a difference is cheapest to fix while the port is in front of you. OUT.lean is rewritten by each run, so
name all handlers that are finished. Handlers must have the form `def NAME (..) : SolanaM Unit := do` at REV.

Checked on real ports: Reward 4 of 5 handlers and EWMA `Init`, each in under a minute on a busy machine. Open there: Reward `SubmitBid` (a check that is
always true), EWMA `Crank` and `TriggerSettle` (a byte stored as part of a word).
