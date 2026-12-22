# After porting a handler to the DSL: do not write the equivalence proof

    .claude/skills/ripsolve/port.sh PROJECT REV FILE OUT.lean HANDLER..
    # e.g.  port.sh . 08f9fd0 Percolator/RewardModule.lean Percolator/Reward/Proofs/RewardDslEq.lean handleStartEpoch handleSettleEpoch

For each handler it proves `HANDLER_eq : HANDLER input = (do <its text at REV>)`, for every input and state. The old text comes from git: **do not
copy it, and do not write `…Ref` definitions.** `lake build` FILE's module first; nothing else has to compile.
The old proofs of the handler go on with `rw [HANDLER_eq]` where they unfolded the handler, and stay as they are otherwise.

| Answer | What to do |
|---|---|
| `same HANDLER` | Done. The theorem is in OUT.lean, as plain Lean, checked with the three standard axioms. Do not read or edit it. |
| `open HANDLER: first difference …` | Read these few lines only. A changed check, field or order: fix the port, unless the change is intended. The same thing written differently: prove that one small step by hand and keep the rest. |
| `unchanged HANDLER` | Nothing was compared: the handler and all it reaches have the same text at REV. REV must be the last commit **before** the port. `git merge-base HEAD origin/main` is that only until the port is merged; after that it is the port itself. |
| `open HANDLER: helper NAME changed since REV` | The handler's text calls NAME, and NAME (a helper, a constant, an error code) is not what it was. Its first difference stands below. If it is only written differently, the tool proves `NAME_eq` itself and says `same`. |
| `open HANDLER: out of time` | Give it more: `T=900 port.sh …`. If that fails too, the port changes how something is stored (such as one word written for a byte), and that step needs a lemma by hand. |

The old text is read with today's helpers, so every definition it reaches, directly or through others, is compared with its text at REV too, in
lean-svm as well. Moving one to another file with the same text is fine.

Run it after each handler, not at the end: a difference is cheapest to fix while the port is in front of you. OUT.lean is rewritten by each run, so
name all handlers that are finished. Handlers must have the form `def NAME (..) : SolanaM Unit := do` at REV.

What may differ and still be `same`: names and helpers, the order of reads among the checks (no store or call between), a check that always holds or
was made before. What may not: a read that moves across a store or a call (they agree only if the accounts do not overlap, which this equality cannot
assume), the order of stores.

How it works: both versions are walked action by action. The same action on both sides is stepped over without looking inside, a name is unfolded only
where the two differ, and what follows an `if` is compared once, not once per branch. If that
fails, the whole handler is simplified at once, which was the first method. A stopped run takes its Lean processes with it.

**Stores.** Two runs of stores to one account are the same if every word ends the same, whatever the order: a byte or `u32` against the patched word, two
`u32` against one `u64`, a zero fill of fixed length against one store per word. This holds for every memory. Not covered: offsets that are not known numbers
or not aligned, `u16`, and stores to *two* accounts in another order; in some memory the two could overlap, so such a pair is really different.
The same goes for a read of one account that has moved over a store to another.

Checked on real ports, each against the commit before it (`targets/port/landed.sh PROJECT..`): the five Reward handlers, both of the oracle adapter, the
three of the EWMA oracle, the three of the Matcher. Still open: Insurance `InitPool` and Incentives `InitEpochPool`. Both read keys of other accounts before
the stores that they stood between, which is only the same on real transactions. `targets/port/run.sh PROJECT` tests this tool.
