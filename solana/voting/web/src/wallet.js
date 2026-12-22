// Browser wallets through the Wallet Standard, which Phantom, Solflare, Backpack and others follow. Keys never leave the wallet.
import { getWallets } from '@wallet-standard/app';
import { PublicKey } from '@solana/web3.js';

const SIGN = 'solana:signTransaction', CONNECT = 'standard:connect', DISCONNECT = 'standard:disconnect', EVENTS = 'standard:events';
const { get, on } = getWallets();

let wallet = null, account = null, off = null, changed = () => {};
export const onChange = f => { changed = f; on('register', () => f()); };
export const available = () => get().filter(w => w.features[SIGN] && w.features[CONNECT] && w.chains.some(c => c.startsWith('solana:')));
export const address = () => account && new PublicKey(account.publicKey);

const pick = accounts => accounts.find(a => a.chains.some(c => c.startsWith('solana:'))) ?? null;
const remember = name => { try { name ? localStorage.setItem('wallet', name) : localStorage.removeItem('wallet'); } catch { /* storage can be off */ } };

export async function connect(w, silent = false) {
  const { accounts } = await w.features[CONNECT].connect(silent ? { silent } : undefined);
  const a = pick(accounts);
  if (!a) { if (silent) return; throw new Error('The wallet shared no Solana account.'); }
  off?.();
  wallet = w; account = a; remember(w.name);
  off = w.features[EVENTS]?.on('change', ({ accounts }) => { if (accounts) { account = pick(accounts); changed(); } });
  changed();
}
export async function disconnect() {
  const w = wallet;
  off?.(); off = null; wallet = account = null; remember(null); changed();
  await w?.features[DISCONNECT]?.disconnect();
}
/** Connects again to the wallet used last, without asking. */
export async function reconnect() {
  let name = null; try { name = localStorage.getItem('wallet'); } catch { /* storage can be off */ }
  const w = name && !account && available().find(w => w.name === name);
  if (w) await connect(w, true).catch(() => {});
}
export async function sign(tx, chain) {
  if (!wallet || !account) throw new Error('Connect a wallet first.');
  const [out] = await wallet.features[SIGN].signTransaction({ account, chain, transaction: tx.serialize({ requireAllSignatures: false, verifySignatures: false }) });
  return out.signedTransaction;
}
