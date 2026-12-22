import Percolator.Verify.Ripsolve
/-! Reads of a changed state, and of one state at two addresses: both true, not proved yet, and never to be called false. -/
open LeanSVM
theorem reads_apart (s : SvmState) (p q : UInt64) (v : UInt8) (h : p.toNat + 1 ≤ q.toNat) (h2 : q.toNat + 8 ≤ 18446744073709551616) : (s.writeU8 p v).readU64 q = s.readU64 q := by ripsolve
theorem reads_two (s : SvmState) (p q : UInt64) (h : p = q) : s.readU64 p = s.readU64 q := by ripsolve
