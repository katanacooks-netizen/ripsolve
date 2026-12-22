# Website for SolanaVoting

A static site: list polls, start one, vote, and take back the deposit after a poll closes. It has no server of its own; it talks
to a Solana RPC node and to the browser's wallet through the Wallet Standard (Phantom, Solflare, Backpack and others).

    npm install
    npm run dev       # try it; set your wallet to devnet
    npm run build     # dist/ goes on any static host

It uses devnet and its public RPC node, which limits requests. `VITE_RPC=https://… npm run build` sets another devnet node;
the address ends up in the public site, so restrict its key to your domain. **The site is for devnet only:** its texts, wallet
network and explorer links say devnet, and so does the program address in `src/client.js`.

| File | |
|---|---|
| `src/client.js` | addresses, account layout, instructions, error texts |
| `src/wallet.js` | connecting and signing |
| `src/main.js` | the pages |
| `check.mjs` | runs `client.js` against devnet: poll, vote, refused second vote, refund (about a minute) |
| `src/test-wallet.js` | a throwaway wallet for a local validator; not in the built site |

Anyone can post a poll with any text. The site shows questions as plain text but does not filter them, so a public site needs a
way to hide some.
