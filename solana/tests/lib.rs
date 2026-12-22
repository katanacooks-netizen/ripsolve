//! Runs the compiled counter in LiteSVM, a local copy of the Solana runtime. No network, no real wallet.
#![cfg(test)]
use {
    litesvm::{types::TransactionResult, LiteSVM},
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

struct World { svm: LiteSVM, program: Address, authority: Keypair, counter: Keypair }

impl World {
    /// An unused counter account of the program; nothing is initialized.
    fn new() -> Self {
        let so = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../build/counter.so")).expect("run solana/build.sh first");
        let (mut svm, program) = (LiteSVM::new(), Address::new_unique());
        svm.add_program(program, &so).unwrap();
        let mut w = World { svm, program, authority: Keypair::new(), counter: Keypair::new() };
        w.svm.airdrop(&w.authority.pubkey(), 1_000_000_000).unwrap();
        w.set(vec![0; 48], w.program);
        w
    }
    fn ready() -> Self { let mut w = Self::new(); w.init().expect("init"); w }
    fn set(&mut self, data: Vec<u8>, owner: Address) {
        self.svm.set_account(self.counter.pubkey(), Account { lamports: 10_000_000, data, owner, ..Default::default() }).unwrap();
    }
    fn data(&self) -> Vec<u8> { self.svm.get_account(&self.counter.pubkey()).unwrap().data }
    fn count(&self) -> u64 { u64::from_le_bytes(self.data()[40..48].try_into().unwrap()) }
    fn send(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>, payer: &Keypair, more: &[&Keypair]) -> TransactionResult {
        self.svm.expire_blockhash();
        let ix = Instruction { program_id: self.program, accounts, data };
        let msg = Message::new(&[ix], Some(&payer.pubkey()));
        let signers: Vec<&Keypair> = std::iter::once(payer).chain(more.iter().copied()).collect();
        self.svm.send_transaction(Transaction::new(&signers, msg, self.svm.latest_blockhash()))
    }
    fn init(&mut self) -> TransactionResult {
        let (a, c) = (self.authority.insecure_clone(), self.counter.insecure_clone());
        self.send(vec![AccountMeta::new_readonly(a.pubkey(), true), AccountMeta::new(c.pubkey(), true)], vec![0], &a, &[&c])
    }
    fn call(&mut self, data: Vec<u8>) -> TransactionResult {
        let (a, c) = (self.authority.insecure_clone(), self.counter.pubkey());
        self.send(vec![AccountMeta::new_readonly(a.pubkey(), true), AccountMeta::new(c, false)], data, &a, &[])
    }
    /// The call must fail and leave the counter as it was.
    fn refused(&mut self, f: impl FnOnce(&mut Self) -> TransactionResult) {
        let before = self.data();
        assert!(f(self).is_err(), "should have been refused");
        assert_eq!(self.data(), before);
    }
}

fn add(n: u64) -> Vec<u8> { [vec![2], n.to_le_bytes().to_vec()].concat() }

#[test]
fn counts() {
    let mut w = World::ready();
    assert_eq!(w.data()[8..40], w.authority.pubkey().to_bytes());
    assert_eq!(w.count(), 0);
    let cu = w.call(vec![1]).unwrap().compute_units_consumed;
    assert_eq!(w.count(), 1);
    w.call(add(41)).unwrap();
    assert_eq!(w.count(), 42);
    w.call(vec![3]).unwrap();
    assert_eq!(w.count(), 0);
    println!("increment: {cu} compute units");
}

#[test]
fn overflow_is_refused() {
    let mut w = World::ready();
    w.call(add(u64::MAX)).unwrap();
    w.refused(|w| w.call(vec![1]));
    w.refused(|w| w.call(add(1)));
    assert_eq!(w.count(), u64::MAX);
}

#[test]
fn only_the_authority_can_change_it() {
    let mut w = World::ready();
    let thief = Keypair::new();
    w.svm.airdrop(&thief.pubkey(), 1_000_000_000).unwrap();
    let (real, c) = (w.authority.pubkey(), w.counter.pubkey());
    for data in [vec![1], add(5), vec![3]] {
        // a stranger signs, with their own key as the authority
        w.refused(|w| w.send(vec![AccountMeta::new_readonly(thief.pubkey(), true), AccountMeta::new(c, false)], data.clone(), &thief, &[]));
        // the real authority is named but did not sign
        w.refused(|w| w.send(vec![AccountMeta::new_readonly(real, false), AccountMeta::new(c, false)], data, &thief, &[]));
    }
}

#[test]
fn init_happens_once_and_needs_the_counter_signature() {
    let mut w = World::new();
    w.refused(|w| w.call(vec![0])); // the counter did not sign
    w.refused(|w| w.call(vec![1])); // not initialized
    w.init().unwrap();
    w.call(add(7)).unwrap();
    w.refused(|w| w.init());
    assert_eq!(w.count(), 7);
}

#[test]
fn wrong_accounts_and_data_are_refused() {
    let mut w = World::ready();
    for data in [vec![], vec![4], vec![1, 0], vec![2], vec![2, 1, 0, 0], [add(1), vec![0]].concat()] {
        w.refused(|w| w.call(data));
    }
    let good = w.data();
    w.set(good.clone(), Address::new_unique()); // another program owns it
    w.refused(|w| w.call(vec![1]));
    let program = w.program;
    w.set([good.clone(), vec![0]].concat(), program); // wrong size
    w.refused(|w| w.call(vec![1]));
    w.set(good, program);
    let (a, c) = (w.authority.insecure_clone(), w.counter.pubkey());
    w.refused(|w| w.send(vec![AccountMeta::new_readonly(a.pubkey(), true), AccountMeta::new_readonly(c, false)], vec![1], &a, &[])); // read-only
    w.refused(|w| w.send(vec![AccountMeta::new(a.pubkey(), true), AccountMeta::new(a.pubkey(), true)], vec![1], &a, &[])); // the same account twice
    w.call(vec![1]).unwrap();
}
