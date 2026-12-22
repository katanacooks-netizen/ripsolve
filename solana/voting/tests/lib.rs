//! Runs the compiled voting program in LiteSVM, a local copy of the Solana runtime. No network, no real wallet.
#![cfg(test)]
use {
    litesvm::{types::TransactionResult, LiteSVM},
    solana_account::Account,
    solana_address::Address,
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const SYSTEM: Address = Address::new_from_array([0; 32]);
const NOW: i64 = 1_800_000_000;
const CLOSES: u64 = NOW as u64 + 3600;
const YES: u8 = 2;
const NO: u8 = 3;

struct World { svm: LiteSVM, program: Address, creator: Keypair, poll: Address }

fn question(text: &str) -> [u8; 128] { let mut q = [0; 128]; q[..text.len()].copy_from_slice(text.as_bytes()); q }
fn word(d: &[u8], at: usize) -> u64 { u64::from_le_bytes(d[at..at + 8].try_into().unwrap()) }

impl World {
    fn empty() -> Self {
        let so = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../build/voting.so")).expect("run solana/voting/build.sh first");
        let (mut svm, program) = (LiteSVM::new(), Address::new_unique());
        svm.add_program(program, &so).unwrap();
        let mut w = World { svm, program, creator: Keypair::new(), poll: SYSTEM };
        w.time(NOW);
        w.creator = w.wallet();
        w
    }
    /// One open poll.
    fn new() -> Self { let mut w = Self::empty(); w.poll = w.open_poll(CLOSES, "Pineapple on pizza?").unwrap(); w }
    fn time(&mut self, t: i64) { let mut c: Clock = self.svm.get_sysvar(); c.unix_timestamp = t; self.svm.set_sysvar(&c); }
    fn wallet(&mut self) -> Keypair { let k = Keypair::new(); self.svm.airdrop(&k.pubkey(), 1_000_000_000).unwrap(); k }
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> TransactionResult {
        self.svm.expire_blockhash();
        let msg = Message::new(ixs, Some(&signers[0].pubkey()));
        self.svm.send_transaction(Transaction::new(signers, msg, self.svm.latest_blockhash()))
    }
    fn data(&self, a: &Address) -> Vec<u8> { self.svm.get_account(a).map(|x| x.data).unwrap_or_default() }
    fn totals(&self) -> (u64, u64) { let d = self.data(&self.poll); (word(&d, 48), word(&d, 56)) }

    fn create_poll_ixs(&self, poll: Address, closes: u64, q: &[u8]) -> Vec<Instruction> {
        let me = self.creator.pubkey();
        let rent = self.svm.minimum_balance_for_rent_exemption(192);
        let create = [&0u32.to_le_bytes()[..], &rent.to_le_bytes(), &192u64.to_le_bytes(), self.program.as_ref()].concat();
        vec![
            Instruction { program_id: SYSTEM, accounts: vec![AccountMeta::new(me, true), AccountMeta::new(poll, true)], data: create },
            Instruction { program_id: self.program, accounts: vec![AccountMeta::new_readonly(me, true), AccountMeta::new(poll, true)],
                data: [&[0][..], &closes.to_le_bytes(), q].concat() },
        ]
    }
    fn open_poll(&mut self, closes: u64, text: &str) -> Result<Address, Box<dyn std::fmt::Debug>> {
        let (me, poll) = (self.creator.insecure_clone(), Keypair::new());
        let ixs = self.create_poll_ixs(poll.pubkey(), closes, &question(text));
        match self.send(&ixs, &[&me, &poll]) { Ok(_) => Ok(poll.pubkey()), Err(e) => Err(Box::new(e.err)) }
    }
    fn ballot(&self, poll: &Address, voter: &Address) -> Address {
        Address::find_program_address(&[b"BALT", poll.as_ref(), voter.as_ref()], &self.program).0
    }
    fn make_ballot(&self, payer: Address, at: Address, voter: Address) -> Instruction {
        let rent = self.svm.minimum_balance_for_rent_exemption(80);
        Instruction { program_id: self.program,
            accounts: vec![AccountMeta::new(payer, true), AccountMeta::new(at, false), AccountMeta::new_readonly(SYSTEM, false)],
            data: [&[1][..], &rent.to_le_bytes(), self.poll.as_ref(), voter.as_ref()].concat() }
    }
    /// Ops 2 to 4 share this form.
    fn on_ballot(&self, op: u8, voter: AccountMeta, ballot: Address) -> Instruction {
        Instruction { program_id: self.program, accounts: vec![voter, AccountMeta::new(self.poll, false), AccountMeta::new(ballot, false)], data: vec![op] }
    }
    /// What the website sends: create the ballot and vote, in one transaction.
    fn vote(&mut self, who: &Keypair, op: u8) -> TransactionResult {
        let (v, b) = (who.pubkey(), self.ballot(&self.poll, &who.pubkey()));
        let ixs = [self.make_ballot(v, b, v), self.on_ballot(op, AccountMeta::new(v, true), b)];
        self.send(&ixs, &[who])
    }
    fn reclaim(&mut self, who: &Keypair) -> TransactionResult {
        let b = self.ballot(&self.poll, &who.pubkey());
        let ix = self.on_ballot(4, AccountMeta::new(who.pubkey(), true), b);
        self.send(&[ix], &[who])
    }
}

/// The transaction fails with this error of the program, not for another reason.
fn code(r: TransactionResult, want: &str) {
    let e = format!("{:?}", r.expect_err("should have been refused").err);
    assert!(e.contains(want), "refused, but with {e} and not {want}");
}

#[test]
fn a_poll_stores_what_was_given() {
    let w = World::new();
    let d = w.data(&w.poll);
    assert_eq!(d[8..40], w.creator.pubkey().to_bytes());
    assert_eq!(word(&d, 40), CLOSES);
    assert_eq!(w.totals(), (0, 0));
    assert_eq!(d[64..192], question("Pineapple on pizza?"));
}

#[test]
fn long_question_keeps_every_byte() {
    let mut w = World::empty();
    let text: String = ('!'..='~').cycle().take(128).collect();
    let p = w.open_poll(CLOSES, &text).unwrap();
    assert_eq!(w.data(&p)[64..192], *text.as_bytes());
}

#[test]
fn bad_polls_are_refused() {
    let mut w = World::empty();
    for closes in [0, NOW as u64 - 1, NOW as u64] { assert!(format!("{:?}", w.open_poll(closes, "Too late?").unwrap_err()).contains("Custom(6)")); }
    assert!(format!("{:?}", w.open_poll(CLOSES, "").unwrap_err()).contains("Custom(5)"));
    let (me, poll) = (w.creator.insecure_clone(), Keypair::new());
    let ixs = w.create_poll_ixs(poll.pubkey(), CLOSES, &[65; 127]); // one byte short
    code(w.send(&ixs, &[&me, &poll]), "InvalidInstructionData");
}

#[test]
fn a_poll_cannot_be_opened_again() {
    let mut w = World::empty();
    let (me, poll) = (w.creator.insecure_clone(), Keypair::new());
    let ixs = w.create_poll_ixs(poll.pubkey(), CLOSES, &question("First?"));
    w.send(&ixs, &[&me, &poll]).unwrap();
    let before = w.data(&poll.pubkey());
    let again = w.create_poll_ixs(poll.pubkey(), CLOSES + 1, &question("Second?")).remove(1);
    code(w.send(&[again], &[&me, &poll]), "AccountAlreadyInitialized");
    assert_eq!(w.data(&poll.pubkey()), before);
}

#[test]
fn votes_are_counted_and_recorded() {
    let mut w = World::new();
    let voters: Vec<Keypair> = (0..5).map(|_| w.wallet()).collect();
    let mut most = 0;
    for (i, v) in voters.iter().enumerate() {
        let r = w.vote(v, if i < 3 { YES } else { NO }).unwrap();
        most = most.max(r.compute_units_consumed);
        let d = w.data(&w.ballot(&w.poll, &v.pubkey()));
        assert_eq!((&d[8..40], &d[40..72]), (w.poll.as_ref(), v.pubkey().as_ref()));
        assert_eq!(word(&d, 72), if i < 3 { 1 } else { 2 });
    }
    assert_eq!(w.totals(), (3, 2));
    println!("create ballot and vote: at most {most} compute units");
}

#[test]
fn one_vote_per_wallet() {
    let mut w = World::new();
    let v = w.wallet();
    w.vote(&v, YES).unwrap();
    let b = w.ballot(&w.poll, &v.pubkey());
    assert!(w.vote(&v, NO).is_err()); // the ballot exists
    for op in [YES, NO] {
        let ix = w.on_ballot(op, AccountMeta::new(v.pubkey(), true), b);
        code(w.send(&[ix], &[&v]), "Custom(2)");
    }
    // twice in one transaction: neither counts
    let u = w.wallet();
    let b = w.ballot(&w.poll, &u.pubkey());
    let yes = w.on_ballot(YES, AccountMeta::new(u.pubkey(), true), b);
    let ixs = [w.make_ballot(u.pubkey(), b, u.pubkey()), yes.clone(), yes];
    code(w.send(&ixs, &[&u]), "Custom(2)");
    assert_eq!(w.totals(), (1, 0));
}

#[test]
fn nobody_votes_for_somebody_else() {
    let mut w = World::new();
    let (thief, victim) = (w.wallet(), w.wallet());
    // anyone may pay for the empty ballot of another wallet, but only that wallet can use it
    let b = w.ballot(&w.poll, &victim.pubkey());
    let ix = w.make_ballot(thief.pubkey(), b, victim.pubkey());
    w.send(&[ix], &[&thief]).unwrap();
    let ix = w.on_ballot(NO, AccountMeta::new_readonly(victim.pubkey(), false), b);
    code(w.send(&[ix], &[&thief]), "MissingRequiredSignature");
    let ix = w.on_ballot(NO, AccountMeta::new(thief.pubkey(), true), b);
    code(w.send(&[ix], &[&thief]), "Custom(4)");
    assert_eq!(w.totals(), (0, 0));
    let ix = w.on_ballot(YES, AccountMeta::new(victim.pubkey(), true), b);
    w.send(&[ix], &[&victim]).unwrap();
    assert_eq!(w.totals(), (1, 0));
}

#[test]
fn ballots_only_exist_at_their_own_address() {
    let mut w = World::new();
    let v = w.wallet();
    let other = w.open_poll(CLOSES, "Another?").unwrap();
    let elsewhere = w.ballot(&other, &v.pubkey());
    let ix = w.make_ballot(v.pubkey(), elsewhere, v.pubkey());
    code(w.send(&[ix], &[&v]), "Custom(4)");
    // a blank account of the program that is not at the ballot's address, set by hand
    let fake = Address::new_unique();
    w.svm.set_account(fake, Account { lamports: 10_000_000, data: vec![0; 80], owner: w.program, ..Default::default() }).unwrap();
    let ix = w.on_ballot(YES, AccountMeta::new(v.pubkey(), true), fake);
    code(w.send(&[ix], &[&v]), "Custom(4)");
}

#[test]
fn fake_polls_and_ballots_are_refused() {
    let mut w = World::new();
    let v = w.wallet();
    let (real, b) = (w.poll, w.ballot(&w.poll, &v.pubkey()));
    let good = w.data(&real);
    w.poll = Address::new_unique();
    let ballot = w.ballot(&w.poll, &v.pubkey());
    for (owner, size) in [(Address::new_unique(), 192), (w.program, 191), (w.program, 193)] {
        let mut data = good.clone(); data.resize(size, 0);
        w.svm.set_account(w.poll, Account { lamports: 10_000_000, data, owner, ..Default::default() }).unwrap();
        w.svm.set_account(ballot, Account { lamports: 10_000_000, data: vec![0; 80], owner: w.program, ..Default::default() }).unwrap();
        let ix = w.on_ballot(YES, AccountMeta::new(v.pubkey(), true), ballot);
        assert!(w.send(&[ix], &[&v]).is_err());
    }
    w.poll = real;
    let ix = w.on_ballot(YES, AccountMeta::new(v.pubkey(), true), b); // the ballot was never created
    assert!(w.send(&[ix], &[&v]).is_err());
    assert_eq!(w.totals(), (0, 0));
}

#[test]
fn voting_ends_on_time() {
    let mut w = World::new();
    let (a, b) = (w.wallet(), w.wallet());
    w.time(CLOSES as i64 - 1);
    w.vote(&a, YES).unwrap();
    w.time(CLOSES as i64);
    code(w.vote(&b, YES), "Custom(1)");
    assert_eq!(w.totals(), (1, 0));
}

#[test]
fn deposit_comes_back_once_and_only_after_the_end() {
    let mut w = World::new();
    let (v, thief) = (w.wallet(), w.wallet());
    w.vote(&v, YES).unwrap();
    code(w.reclaim(&v), "Custom(3)");
    w.time(CLOSES as i64);
    let b = w.ballot(&w.poll, &v.pubkey());
    let ix = w.on_ballot(4, AccountMeta::new(thief.pubkey(), true), b);
    code(w.send(&[ix], &[&thief]), "Custom(4)");
    let (before, deposit) = (w.svm.get_balance(&v.pubkey()).unwrap(), w.svm.get_balance(&b).unwrap());
    w.reclaim(&v).unwrap();
    assert_eq!(w.svm.get_balance(&v.pubkey()).unwrap(), before + deposit - 5000);
    assert_eq!(w.svm.get_balance(&b).unwrap_or(0), 0);
    assert!(w.reclaim(&v).is_err());
    code(w.vote(&v, NO), "Custom(1)"); // a new ballot is possible, a new vote is not
    assert_eq!(w.totals(), (1, 0)); // the result stays
}

#[test]
fn money_sent_ahead_does_not_block_a_vote() {
    let mut w = World::new();
    let v = w.wallet();
    let b = w.ballot(&w.poll, &v.pubkey());
    w.svm.airdrop(&b, 1_000_000).unwrap();
    w.vote(&v, YES).unwrap();
    assert_eq!(w.totals(), (1, 0));
}

#[test]
fn junk_instructions_are_refused() {
    let mut w = World::new();
    let v = w.wallet();
    let b = w.ballot(&w.poll, &v.pubkey());
    let ix = w.make_ballot(v.pubkey(), b, v.pubkey());
    w.send(&[ix], &[&v]).unwrap();
    for data in [vec![], vec![5], vec![255], vec![2, 0], vec![0], vec![1], vec![4, 4]] {
        let mut ix = w.on_ballot(0, AccountMeta::new(v.pubkey(), true), b);
        ix.data = data;
        assert!(w.send(&[ix], &[&v]).is_err());
    }
    let poll = w.poll;
    let mut ix = w.on_ballot(YES, AccountMeta::new(v.pubkey(), true), b);
    ix.accounts[2] = AccountMeta::new(poll, false); // the same account twice
    assert!(w.send(&[ix], &[&v]).is_err());
    let mut ix = w.on_ballot(YES, AccountMeta::new(v.pubkey(), true), b);
    ix.accounts[1].is_writable = false;
    assert!(w.send(&[ix], &[&v]).is_err());
    assert_eq!(w.totals(), (0, 0));
}
