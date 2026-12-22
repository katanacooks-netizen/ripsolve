// node check.mjs WALLET.json [RPC]: opens a poll, votes and refuses a second vote, with the code that the site uses.
// Never on mainnet: it stops unless the network is devnet or a local validator.
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';
import { Connection, Keypair, SYSVAR_CLOCK_PUBKEY } from '@solana/web3.js';
import * as chain from './src/client.js';

const rpc = process.argv[3] ?? 'https://api.devnet.solana.com';
const c = new Connection(rpc, 'confirmed');
const local = /\/\/(localhost|127\.0\.0\.1)/.test(rpc);
assert(local || await c.getGenesisHash() === 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG', 'not devnet');
const me = Keypair.fromSecretKey(new Uint8Array(JSON.parse(readFileSync(process.argv[2]))));
const poll = Keypair.generate(), voter = me.publicKey, key = poll.publicKey;
const signWith = (...keys) => async tx => { tx.partialSign(...keys); return tx.serialize(); };
const fails = async (tx, words) => { try { await chain.send(c, tx, voter, signWith(me)); } catch (e) { assert.match(chain.explain(e), words); return; } assert.fail(`not refused: ${words}`); };

const question = 'Should this program go to mainnet one day? 🗳️', closes = Math.floor(Date.now() / 1000) + 50;
await chain.send(c, await chain.createPollTx(c, { creator: voter, poll: key, question, closes }), voter, signWith(me, poll));
let p = await chain.fetchPoll(c, key);
assert.equal(p.question, question); assert.equal(p.closes, closes); assert(p.creator.equals(voter)); assert.deepEqual([p.yes, p.no], [0, 0]);
console.log('ok poll', key.toBase58());
await chain.send(c, await chain.voteTx(c, { voter, poll: key, choice: 'yes' }), voter, signWith(me));
p = await chain.fetchPoll(c, key);
assert.deepEqual([p.yes, p.no], [1, 0]); assert.equal((await chain.fetchBallot(c, key, voter)).choice, 'yes');
console.log('ok vote');
await fails(await chain.voteTx(c, { voter, poll: key, choice: 'no' }), /already voted/);
await fails(chain.reclaimTx({ voter, poll: key }), /once the poll is closed/);
console.log('ok second vote and early refund refused');
assert((await chain.fetchPolls(c)).some(x => x.address.equals(key)));
console.log('ok listed');
// the network's clock counts, and it can be behind this computer's
const clock = async () => Number((await c.getAccountInfo(SYSVAR_CLOCK_PUBKEY, 'confirmed')).data.readBigInt64LE(32));
const wait = seconds => new Promise(r => setTimeout(r, seconds * 1000));
await wait(Math.max(0, closes - Date.now() / 1000) + 8);
while (await clock() < closes) await wait(local ? 1 : 8);
const before = await c.getBalance(voter, 'confirmed'), { deposit } = await chain.fetchBallot(c, key, voter);
await chain.send(c, chain.reclaimTx({ voter, poll: key }), voter, signWith(me));
assert.equal(await c.getBalance(voter, 'confirmed'), before + deposit - 5000);
assert.equal(await chain.fetchBallot(c, key, voter), null);
await fails(await chain.voteTx(c, { voter, poll: key, choice: 'no' }), /already closed/);
p = await chain.fetchPoll(c, key); assert.deepEqual([p.yes, p.no], [1, 0]);
console.log('ok refund after closing; no new vote; the result stays 1 to 0');
