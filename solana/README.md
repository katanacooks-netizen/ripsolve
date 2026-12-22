# SolanaCounter

A small Solana program written in Lean 4, built on [ripsolve](https://github.com/aeyakovenko/ripsolve) and
[lean-svm](https://github.com/aeyakovenko/lean-svm). A counter that only its authority can change.

**Experimental and unaudited. Do not use it with real funds.**

| File | |
|---|---|
| `SolanaCounter.lean` | the program |
| `Proofs.lean` | for each instruction, exactly when it succeeds and what it writes |
| `tests/` | runs the compiled program in LiteSVM, a local Solana runtime |
| `build.sh` | compiles the program to `build/counter.so` |

## What is checked

* **Proofs:** ripsolve proves all four statements in `Proofs.lean` (initialize, increment, add, reset), and Lean checks the
  proofs. They are about the Lean program, not about the compiled bytes: the compiler itself is trusted here.
* **Tests:** five LiteSVM tests run the compiled bytes: normal use, overflow, strangers, a second initialization, and wrong
  accounts or data.

## Build, test, prove

Needs Linux, Rust, Python 3 and elan with Lean 4.36.0. Clone `percolator-lean` next to this repository. The first commit in
`lean/REVS` is too old for ripsolve's `ExitStep` proofs; this one works:

    git clone https://github.com/aeyakovenko/percolator-lean ../percolator-lean
    cd ../percolator-lean
    git checkout 4e3b17c3f127dbac3fa1197d39845a95433bc7fd
    V=LeanSVM.Verify
    lake build @lean-svm/lean-svm Percolator.Verify.Ripsolve Percolator.Audit.ExitStep $V.DslEvent $V.DslSubWordAndSize \
      $V.HandlerCpiWriteback $V.DslGenericEntry $V.StrictInputCore $V.ConstructivePdaTransferAuto

The build needs several GB of memory; `LEAN_NUM_THREADS=2` lowers that. Then, in this repository:

    bash solana/build.sh
    (cd solana/tests && cargo test)
    .claude/skills/ripsolve/prove.sh setup
    .claude/skills/ripsolve/prove.sh ../percolator-lean solana/Proofs.lean solana/build/Proofs.proved.lean
