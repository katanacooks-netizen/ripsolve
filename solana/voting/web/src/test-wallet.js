// A throwaway wallet for trying the site against a local validator. Only `VITE_TEST_WALLET=1 npm run dev` loads it; it is not in the built site.
import { registerWallet } from '@wallet-standard/wallet';
import { Keypair, Transaction } from '@solana/web3.js';

export async function install(connection) {
  const stored = sessionStorage.getItem('test-wallet');
  const key = stored ? Keypair.fromSecretKey(new Uint8Array(JSON.parse(stored))) : Keypair.generate();
  sessionStorage.setItem('test-wallet', JSON.stringify([...key.secretKey]));
  if (!stored) await connection.requestAirdrop(key.publicKey, 1e9);
  const chains = ['solana:devnet', 'solana:localnet'], features = ['solana:signTransaction'];
  const account = { address: key.publicKey.toBase58(), publicKey: key.publicKey.toBytes(), chains, features };
  registerWallet({
    version: '1.0.0', name: 'Test wallet', chains, accounts: [account],
    icon: 'data:image/svg+xml;base64,' + btoa('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 8 8"><rect width="8" height="8" fill="gray"/></svg>'),
    features: {
      'standard:connect': { version: '1.0.0', connect: async () => ({ accounts: [account] }) },
      'solana:signTransaction': {
        version: '1.0.0', supportedTransactionVersions: ['legacy'],
        signTransaction: async (...inputs) => inputs.map(i => { const tx = Transaction.from(i.transaction); tx.partialSign(key); return { signedTransaction: new Uint8Array(tx.serialize()) }; }),
      },
    },
  });
}
