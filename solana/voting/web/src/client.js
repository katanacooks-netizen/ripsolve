// Everything that knows the program: addresses, account layout, instructions, errors. No page code; scripts use it too.
import { PublicKey, SystemProgram, Transaction, TransactionInstruction } from '@solana/web3.js';

export const PROGRAM = new PublicKey('3CAkGqu2xYCgVk6vCHEoKvWa9iRcexkiEmZVpT2p8BUx');
export const QUESTION_BYTES = 128;
const POLL_SIZE = 192, BALLOT_SIZE = 80;
const POLL_MAGIC = 'RVPOLL01', BALLOT_MAGIC = 'RVBALL01';
const text = new TextEncoder();

const u64 = n => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
const join = (...parts) => { const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0)); let at = 0; for (const p of parts) { out.set(p, at); at += p.length; } return out; };
const read = (d, at) => Number(new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(at, true));
const magic = d => String.fromCharCode(...d.subarray(0, 8));
const signer = (pubkey, isWritable = false) => ({ pubkey, isSigner: true, isWritable });
const writable = pubkey => ({ pubkey, isSigner: false, isWritable: true });
const readonly = pubkey => ({ pubkey, isSigner: false, isWritable: false });
const call = (keys, data) => new TransactionInstruction({ programId: PROGRAM, keys, data });

export const questionBytes = q => text.encode(q.trim());

/** Control characters, and those that reorder text, are not shown: anyone can write a question. */
const clean = s => s.replace(/[\u0000-\u001f\u007f-\u009f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g, ' ').trim();

export function decodePoll(address, d) {
  if (d.length !== POLL_SIZE || magic(d) !== POLL_MAGIC) return null;
  const q = d.subarray(64, 192), end = q.indexOf(0);
  return {
    address, creator: new PublicKey(d.subarray(8, 40)), closes: read(d, 40), yes: read(d, 48), no: read(d, 56),
    question: clean(new TextDecoder().decode(end < 0 ? q : q.subarray(0, end))) || '(unreadable question)',
  };
}

export async function fetchPolls(connection) {
  const all = await connection.getProgramAccounts(PROGRAM, { commitment: 'confirmed', filters: [{ dataSize: POLL_SIZE }] });
  return all.map(a => decodePoll(a.pubkey, a.account.data)).filter(Boolean);
}
export async function fetchPoll(connection, address) {
  const a = await connection.getAccountInfo(address, 'confirmed');
  return a && a.owner.equals(PROGRAM) ? decodePoll(address, a.data) : null;
}

export const ballotAddress = (poll, voter) => PublicKey.findProgramAddressSync([text.encode('BALT'), poll.toBytes(), voter.toBytes()], PROGRAM)[0];

/** null: no ballot yet. Otherwise its choice ('yes', 'no', or null if it is still empty) and the deposit in lamports. */
export async function fetchBallot(connection, poll, voter) {
  const a = await connection.getAccountInfo(ballotAddress(poll, voter), 'confirmed');
  if (!a || !a.owner.equals(PROGRAM)) return null;
  return { deposit: a.lamports, choice: magic(a.data) === BALLOT_MAGIC ? [null, 'yes', 'no'][read(a.data, 72)] : null };
}

/** What the network asks to store a poll and a ballot, in lamports. It differs between networks. */
export async function deposits(connection) {
  const [poll, ballot] = await Promise.all([POLL_SIZE, BALLOT_SIZE].map(n => connection.getMinimumBalanceForRentExemption(n)));
  return { poll, ballot };
}

export async function createPollTx(connection, { creator, poll, question, closes }) {
  const q = questionBytes(question);
  if (!q.length) throw new Error('Write a question first.');
  if (q.length > QUESTION_BYTES) throw new Error('The question is too long.');
  const padded = new Uint8Array(QUESTION_BYTES); padded.set(q);
  const lamports = await connection.getMinimumBalanceForRentExemption(POLL_SIZE);
  return new Transaction().add(
    SystemProgram.createAccount({ fromPubkey: creator, newAccountPubkey: poll, lamports, space: POLL_SIZE, programId: PROGRAM }),
    call([signer(creator), signer(poll, true)], join([0], u64(closes), padded)));
}

/** Creates the ballot unless it is there already, and votes, in one transaction. */
export async function voteTx(connection, { voter, poll, choice }) {
  const tx = new Transaction(), ballot = ballotAddress(poll, voter);
  if (!await fetchBallot(connection, poll, voter)) {
    const lamports = await connection.getMinimumBalanceForRentExemption(BALLOT_SIZE);
    tx.add(call([signer(voter, true), writable(ballot), readonly(SystemProgram.programId)], join([1], u64(lamports), poll.toBytes(), voter.toBytes())));
  }
  return tx.add(call([signer(voter), writable(poll), writable(ballot)], new Uint8Array([choice === 'yes' ? 2 : 3])));
}

export const reclaimTx = ({ voter, poll }) =>
  new Transaction().add(call([signer(voter, true), readonly(poll), writable(ballotAddress(poll, voter))], new Uint8Array([4])));

/** `sign` gets the transaction with payer and blockhash set and returns its signed bytes. */
export async function send(connection, tx, payer, sign) {
  const { blockhash, lastValidBlockHeight } = await connection.getLatestBlockhash('confirmed');
  tx.feePayer = payer; tx.recentBlockhash = blockhash;
  const signature = await connection.sendRawTransaction(await sign(tx), { preflightCommitment: 'confirmed' });
  await confirm(connection, signature, lastValidBlockHeight);
  return signature;
}
export async function confirm(connection, signature, lastValidBlockHeight) {
  for (;;) {
    await new Promise(r => setTimeout(r, 1500));
    const s = (await connection.getSignatureStatuses([signature])).value[0];
    if (s?.err) throw new Error(JSON.stringify(s.err));
    if (s && s.confirmationStatus !== 'processed') return;
    if (!s && await connection.getBlockHeight('confirmed') > lastValidBlockHeight) throw new Error('The network did not include the transaction in time. Nothing happened; try again.');
  }
}

const CODES = {
  1: 'This poll is already closed.', 2: 'This wallet has already voted in this poll.', 3: 'The deposit can be taken back once the poll is closed. If it closed just now, try again in a minute: the network clock runs slightly behind.',
  4: 'This ballot does not belong to this wallet and poll.', 5: 'Write a question first.', 6: 'The closing time must be in the future.',
};
/** What to tell a person about a failed transaction. */
export function explain(error) {
  const all = `${error?.message ?? error} ${(error?.logs ?? []).join(' ')}`;
  const hex = all.match(/custom program error: 0x([0-9a-f]+)/i), json = all.match(/"Custom":(\d+)/);
  const code = hex ? parseInt(hex[1], 16) : json ? Number(json[1]) : null;
  if (/insufficient (lamports|funds)|debit an account|no record of a prior credit/i.test(all)) return 'This wallet does not have enough SOL for the deposit and fee.';
  if (code !== null && CODES[code]) return CODES[code];
  if (/reject|denied|cancel/i.test(all)) return 'You declined the request in your wallet. Nothing was sent.';
  if (/429|Too many requests/i.test(all)) return 'The network connection is busy. Wait a few seconds and try again.';
  return error?.message || 'Something went wrong. Nothing was sent.';
}
