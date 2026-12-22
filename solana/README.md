# SolanaCounter

A small Solana program written in Lean 4, built on [ripsolve](https://github.com/aeyakovenko/ripsolve) and
[lean-svm](https://github.com/aeyakovenko/lean-svm). A counter that only its authority can change.

**Experimental and unaudited. Do not use it with real funds.**

Status: the five LiteSVM tests pass. The statements in `Proofs.lean` have **not been proved yet**, and `build.sh` has not
been run from start to finish.

| File | |
|---|---|
| `SolanaCounter.lean` | the program |
| `Proofs.lean` | for each instruction, when it succeeds and what it writes, for ripsolve to prove |
| `tests/` | runs the compiled program in LiteSVM, a local Solana runtime |
| `build.sh` | compiles the program to `build/counter.so` |

## Build and test

Needs Linux, Rust, and elan with Lean 4.36.0. Clone `percolator-lean` next to this repository, at the first commit in
`lean/REVS`, and copy `lean/Percolator/Verify/Ripsolve.lean` to `Percolator/Verify/Ripsolve.lean` there. Then, in that checkout:

    lake build @lean-svm/lean-svm LeanSVM.Verify Percolator.Verify.Ripsolve Percolator.Audit.ExitStep

And in this repository:

    bash solana/build.sh
    (cd solana/tests && cargo test)
    .claude/skills/ripsolve/prove.sh setup
    .claude/skills/ripsolve/prove.sh ../percolator-lean solana/Proofs.lean solana/build/Proofs.proved.lean
