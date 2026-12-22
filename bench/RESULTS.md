# Does the tool save model tokens?

Run the tool with no model first. Call a model only for a `gap`, a `false` answer or a statement that is not written yet.

Six rows of arithmetic promises about percolator-lean at 5a6f75c. The statements were given. Every one of the 12 model sessions ended with a file that Lean accepts, with the statements unchanged. Tokens include rereads of the context.

| Row | Tool, no model | Sonnet with the tool and its skill | Sonnet alone |
|---|---|---|---|
| Reward | 3.0 s, 0 tokens | 51.6k tokens, 8 s (never called the tool) | 41.3k tokens, 7 s |
| InsFirst | 2.9 s, 0 tokens | 86.2k tokens, 15 s | 55.6k tokens, 9 s |
| ClaimHaircut | 9.8 s, 0 tokens | 82.7k tokens, 29 s | 117.0k tokens, 24 s |
| VaultExit | 3.7 s, 0 tokens | 92.8k tokens, 17 s | 201.4k tokens, 36 s |
| ClaimExact | 11.0 s, 0 tokens | 80.8k tokens, 28 s | 254.7k tokens, 39 s |
| WithdrawExact | 11.5 s, 0 tokens | 93.6k tokens, 31 s | at least 116.6k tokens, 19 s |

With a model driving it, the tool used fewer tokens on four of six rows and less time on two of six.

Limits:
- One run per cell, on a machine with a load above 70. Small differences mean nothing.
- The last cell was cut off by the token cap after the session had written an accepted file. Its real cost is higher.
- The planned cap was 1.5M tokens; 1.56M were used, because the cap was split over two scripts with the wrong split.
- The skill was edited after the first four rows. ClaimExact and WithdrawExact ran with the edited skill. Reruns of the first four rows with it (51.5k, 60.9k, 58.6k, 114.3k tokens) are tuned and do not count.
- The "Order of work" section of the skill was written after these runs. Its effect is not yet measured.
- The tokens spent on building the tool are not included.

Setup: claude-sonnet-5-6, medium effort, a fresh sandboxed session per cell, the same prompt in both arms, compiled project and sources available, no old proofs.

## Rows with traces and harder products

Here a model wrote the statements, the intermediate facts and the lifting over a trace; the tool wrote the step proofs. "Text" is the length of that source file divided by four. The tokens that the model read and thought were **not metered**, and building the tool in between is not included, so this is not a measured saving. The same rows without the tool were not run.

| Row | Text the model wrote, about | Runs of the tool | Of these, runs after which the tool was improved |
|---|---|---|---|
| protected_payout_never_shrinks | 900 tokens | 2 | 1 |
| insPoolTrace_nav_nondecreasing | 800 tokens | 4 | 2 |
| bounty_pv_sequential_redemptions | 500 tokens | 1 | 0 |
| ins_deposit_min_shares_bound | 800 tokens | 5 | 4 |
| claims after a resolution (two old rows) | 1600 tokens | 4 | 3 |
| resolve_winner_haircut_bound | 300 tokens | 1 | 1 |
