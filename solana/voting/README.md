# SolanaVoting

Public yes/no polls on Solana, written in Lean 4 and built like the counter in [`solana/`](../README.md). Anyone can open a
poll with a closing time, and every wallet has one public, final vote in it.

**Experimental and unaudited. Not for elections or decisions with real stakes:** one vote per wallet is not one vote per
person, because anyone can make many wallets.

| File | |
|---|---|
| `SolanaVoting.lean` | the program; its header lists accounts, data and instructions |
| `Proofs.lean` | for four of the five instructions, exactly when they succeed and what they write |
| `tests/` | runs the compiled program in LiteSVM, a local Solana runtime |
| `build.sh` | compiles the program to `build/voting.so` |
| [`web/`](web/README.md) | the website |

On devnet: `3CAkGqu2xYCgVk6vCHEoKvWa9iRcexkiEmZVpT2p8BUx`.

## What is checked

**Proved** by ripsolve and checked by Lean, about the Lean program:

* A vote succeeds only if the voter signs, the poll is still open, and the ballot is the one at the address of this poll and
  wallet and is still empty. It adds one to the chosen total, fills in the ballot, and changes no other account data.
* Opening a poll needs an unused account, a closing time in the future and a question, and starts at 0 to 0.
* A deposit goes back only to the voter it belongs to, and only once the poll is over. The poll is not changed.
* So no instruction covered here lets anyone, the creator included, edit totals, reopen a poll or empty a used ballot
  while the poll is open.

**Only tested, not proved:** creating the empty ballot, because it calls the System program and ripsolve does not support that
yet. The compiler from Lean to Solana bytes is trusted. Whoever holds the upgrade key can replace the whole program.

**Known limits:** a poll cannot be edited or deleted, so its deposit stays locked. Times come from the Solana clock, which can
be off by some seconds.

## Build, test, prove

Set up as in [`solana/README.md`](../README.md). Then, in this repository:

    bash solana/voting/build.sh
    (cd solana/voting/tests && cargo test)
    .claude/skills/ripsolve/prove.sh ../percolator-lean solana/voting/Proofs.lean solana/voting/build/Proofs.proved.lean

If ripsolve answers `unknown module prefix 'SolanaVoting'`, it still uses a module list from before `build.sh` ran: delete
`.state/dump` and run it again.
