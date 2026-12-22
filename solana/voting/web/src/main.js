import { Connection, Keypair, PublicKey } from '@solana/web3.js';
import * as chain from './client.js';
import * as wallet from './wallet.js';

const RPC = import.meta.env.VITE_RPC || 'https://api.devnet.solana.com';
const LOCAL = /\/\/(localhost|127\.0\.0\.1)/.test(RPC);
const CHAIN = LOCAL ? 'solana:localnet' : 'solana:devnet';
const connection = new Connection(RPC, 'confirmed');
const page = document.getElementById('page');

/** Makes an element. Text always goes in as text, never as HTML. */
function el(tag, props = {}, ...children) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) k in e ? (e[k] = v) : e.setAttribute(k, v);
  e.append(...children.flat().filter(c => c !== null && c !== undefined && c !== false));
  return e;
}
const short = key => { const s = key.toBase58(); return `${s.slice(0, 4)}…${s.slice(-4)}`; };
const sol = lamports => `${(lamports / 1e9).toLocaleString(undefined, { maximumFractionDigits: 6 })} SOL`;
const when = s => s < 8e12 ? new Date(s * 1000).toLocaleString(undefined, { dateStyle: 'medium', timeStyle: 'short' }) : 'the far future';
const isOpen = p => Date.now() / 1000 < p.closes;
const votes = n => `${n.toLocaleString()} ${n === 1 ? 'vote' : 'votes'}`;
const explorer = key => el('a', { href: `https://explorer.solana.com/address/${key.toBase58()}?cluster=${LOCAL ? 'custom' : 'devnet'}`, target: '_blank', rel: 'noopener' }, short(key));

let asked = null;
/** Asked once; a failed answer is not kept. */
const deposits = () => asked ??= chain.deposits(connection).catch(e => { asked = null; throw e; });

function bars(p) {
  const total = p.yes + p.no;
  const row = (name, n) => {
    const share = total ? Math.round(n / total * 100) : 0;
    return el('div', { className: `row ${name.toLowerCase()}` },
      el('span', {}, name), el('div', { className: 'track' }, el('div', { className: 'fill', style: `width:${share}%` })), el('span', { className: 'num' }, `${share}% (${n.toLocaleString()})`));
  };
  return el('div', { className: 'bars' }, row('Yes', p.yes), row('No', p.no));
}

/* ---------- pages ---------- */

let run = 0, stop = () => {};
/** Replaces the page, unless the person has already gone on to another one. */
const show = (id, ...content) => { if (id === run) page.replaceChildren(...content.filter(Boolean)); };

async function listPage(id) {
  show(id, el('h1', {}, 'Polls'), el('p', { className: 'quiet' }, 'Loading polls…'));
  const polls = await chain.fetchPolls(connection);
  const open = polls.filter(isOpen).sort((a, b) => a.closes - b.closes), closed = polls.filter(p => !isOpen(p)).sort((a, b) => b.closes - a.closes);
  const item = p => el('li', {}, el('a', { href: `#/poll/${p.address.toBase58()}` },
    el('strong', {}, p.question), el('span', { className: 'quiet' }, `${isOpen(p) ? 'Closes' : 'Closed'} ${when(p.closes)}, ${votes(p.yes + p.no)}`)), bars(p));
  show(id, el('h1', {}, 'Polls'),
    open.length ? el('ul', { className: 'polls' }, open.map(item)) : el('p', {}, 'No open polls right now. ', el('a', { href: '#/new' }, 'Start one'), '.'),
    closed.length > 0 && el('h2', {}, 'Closed'), closed.length > 0 && el('ul', { className: 'polls' }, closed.map(item)));
}

async function pollPage(id, address) {
  let key; try { key = new PublicKey(address); } catch { return show(id, el('h1', {}, 'Poll not found'), el('p', {}, 'This link does not name a poll. ', el('a', { href: '#/' }, 'See all polls'))); }
  show(id, el('p', { className: 'quiet' }, 'Loading poll…'));
  let poll = await chain.fetchPoll(connection, key);
  if (!poll) return show(id, el('h1', {}, 'Poll not found'), el('p', {}, 'There is no poll at this address. ', el('a', { href: '#/' }, 'See all polls')));
  const me = wallet.address(), cost = await deposits();
  let ballot = me && await chain.fetchBallot(connection, key, me), note = '', bad = false, busy = false;

  const act = async (doing, done, makeTx) => {
    busy = true; bad = false; note = doing; draw();
    try {
      await chain.send(connection, await makeTx(), me, tx => wallet.sign(tx, CHAIN));
      note = done;
    } catch (e) { note = chain.explain(e); bad = true; }
    try { [poll, ballot] = await Promise.all([chain.fetchPoll(connection, key).then(p => p ?? poll), chain.fetchBallot(connection, key, me)]); } catch { /* the page keeps the last numbers */ }
    busy = false; draw();
  };
  const vote = choice => act('Approve the vote in your wallet…', `Your ${choice} vote is counted.`, () => chain.voteTx(connection, { voter: me, poll: key, choice }));

  function actions() {
    if (ballot?.choice && !isOpen(poll)) return [
      el('p', {}, `You voted ${ballot.choice}.`),
      el('button', { disabled: busy, onclick: () => act('Approve the refund in your wallet…', 'Your deposit is back in your wallet.', async () => chain.reclaimTx({ voter: me, poll: key })) }, `Take back deposit (${sol(ballot.deposit)})`)];
    if (ballot?.choice) return [el('p', {}, `You voted ${ballot.choice}. After the poll closes, come back here to take back your deposit of ${sol(ballot.deposit)}.`)];
    if (!isOpen(poll)) return [];
    if (!me) return [el('button', { className: 'main', onclick: chooseWallet }, 'Connect wallet to vote')];
    return [
      el('div', { className: 'choices' },
        el('button', { className: 'main', disabled: busy, onclick: () => vote('yes') }, 'Vote yes'),
        el('button', { className: 'main', disabled: busy, onclick: () => vote('no') }, 'Vote no')),
      el('p', { className: 'quiet' }, `Your vote is public and cannot be changed. You pay a small network fee and a deposit of ${sol(cost.ballot)}, which you can take back after the poll closes.`)];
  }
  function draw() {
    show(id, el('p', { className: 'quiet' }, `${isOpen(poll) ? 'Open until' : 'Closed'} ${when(poll.closes)}`), el('h1', {}, poll.question), bars(poll),
      el('div', { className: 'actions' }, actions()), el('p', { className: bad ? 'note bad' : 'note', role: 'status' }, note),
      el('p', { className: 'quiet' }, votes(poll.yes + poll.no), '. Started by ', explorer(poll.creator), '. Poll account ', explorer(key), '.'));
  }
  draw();
  const watch = connection.onAccountChange(key, a => { const p = chain.decodePoll(key, a.data); if (p) { poll = p; draw(); } }, { commitment: 'confirmed' });
  const end = isOpen(poll) && poll.closes * 1000 - Date.now() < 2 ** 31 ? setTimeout(draw, poll.closes * 1000 - Date.now() + 1000) : 0;
  const leave = () => { connection.removeAccountChangeListener(watch); clearTimeout(end); };
  if (id === run) stop = leave; else leave();
}

const draft = { question: '', closes: '' };
async function newPage(id) {
  const cost = await deposits();
  const local = ms => { const d = new Date(ms); return new Date(ms - d.getTimezoneOffset() * 60000).toISOString().slice(0, 16); };
  draft.closes ||= local(Date.now() + 7 * 86400000);
  const left = el('span', { className: 'quiet', id: 'left' }), note = el('p', { className: 'note', role: 'status' });
  const count = () => { const n = chain.QUESTION_BYTES - chain.questionBytes(draft.question).length; left.textContent = n < 0 ? `${-n} too many` : `${n} characters left`; left.classList.toggle('bad', n < 0); };
  const question = el('textarea', { id: 'question', rows: 3, required: true, value: draft.question, oninput: e => { draft.question = e.target.value; count(); }, 'aria-describedby': 'left' });
  const closes = el('input', { id: 'closes', type: 'datetime-local', required: true, value: draft.closes, min: local(Date.now() + 60000), oninput: e => { draft.closes = e.target.value; } });
  const me = wallet.address();
  const button = el('button', { className: 'main', type: me ? 'submit' : 'button', onclick: me ? null : chooseWallet }, me ? 'Start poll' : 'Connect wallet to start a poll');
  const say = (t, bad = false) => { note.textContent = t; note.classList.toggle('bad', bad); };
  const submit = async e => {
    e.preventDefault();
    if (!me) return;
    const at = Math.floor(new Date(closes.value).getTime() / 1000);
    if (!(at > Date.now() / 1000 + 30)) return say('Choose a closing time in the future.', true);
    button.disabled = true; say('Approve the poll in your wallet…');
    try {
      const poll = Keypair.generate(); // only signs the creation; the program owns the account from then on
      const tx = await chain.createPollTx(connection, { creator: me, poll: poll.publicKey, question: question.value, closes: at });
      await chain.send(connection, tx, me, async tx => { tx.partialSign(poll); return wallet.sign(tx, CHAIN); });
      draft.question = draft.closes = '';
      if (id === run) location.hash = `#/poll/${poll.publicKey.toBase58()}`;
    } catch (err) { say(chain.explain(err), true); button.disabled = false; }
  };
  count();
  show(id, el('h1', {}, 'New poll'), el('form', { onsubmit: submit },
    el('label', { htmlFor: 'question' }, 'Question people can answer with yes or no'), question, left,
    el('label', { htmlFor: 'closes' }, 'Closes (your local time)'), closes,
    el('p', { className: 'quiet' }, `A poll is public and cannot be edited or deleted. You pay a small network fee and ${sol(cost.poll)} to store it, which you do not get back.`),
    button, note));
}

async function route() {
  const id = ++run;
  stop(); stop = () => {};
  const [, name, arg] = location.hash.split('/');
  try {
    if (name === 'poll') await pollPage(id, arg);
    else if (name === 'new') await newPage(id);
    else await listPage(id);
  } catch (e) {
    console.error(e);
    show(id, el('h1', {}, 'Could not load'), el('p', {}, chain.explain(e)), el('button', { onclick: route }, 'Try again'));
  }
}

/* ---------- wallet ---------- */

const dialog = document.getElementById('wallets');
function chooseWallet() {
  const found = wallet.available(), note = el('p', { className: 'note bad', role: 'status' });
  dialog.replaceChildren(el('h2', {}, 'Connect a wallet'),
    found.length ? el('div', { className: 'list' }, found.map(w => el('button', { onclick: async () => {
      try { await wallet.connect(w); dialog.close(); } catch (e) { note.textContent = chain.explain(e); }
    } }, el('img', { src: w.icon, alt: '', width: 24, height: 24 }), w.name)))
      : el('p', {}, 'No Solana wallet found in this browser. Install one such as ', el('a', { href: 'https://phantom.com', target: '_blank', rel: 'noopener' }, 'Phantom'), ' or ',
        el('a', { href: 'https://solflare.com', target: '_blank', rel: 'noopener' }, 'Solflare'), LOCAL ? '.' : ', switch it to devnet, and reload this page.'),
    note, el('button', { onclick: () => dialog.close() }, 'Close'));
  if (!dialog.open) dialog.showModal();
}
function drawWallet() {
  const me = wallet.address();
  document.getElementById('wallet').replaceChildren(me
    ? el('button', { onclick: () => wallet.disconnect(), title: 'Disconnect this wallet' }, `${short(me)}, disconnect`)
    : el('button', { onclick: chooseWallet }, 'Connect wallet'));
}

document.getElementById('network').textContent = LOCAL ? 'Local test network' : 'Solana devnet: a test network, where SOL has no value';
let last = '';
wallet.onChange(() => {
  drawWallet(); wallet.reconnect();
  const now = wallet.address()?.toBase58() ?? '';
  if (now !== last) { last = now; route(); }
});
addEventListener('hashchange', route);
drawWallet();
if (import.meta.env.DEV && import.meta.env.VITE_TEST_WALLET && LOCAL) (await import('./test-wallet.js')).install(connection);
wallet.reconnect();
route();
