import Percolator.Verify.Ripsolve
/-! What Insurance Op 4 needs from the solver, without the handler. -/
theorem capped (req nav back total cap : UInt64) :
    (¬ total = 0 → req.toNat * nav.toNat / total.toNat < 2 ^ 64 → cap = UInt64.ofNat (req.toNat * nav.toNat / total.toNat) → nav ≤ back →
      cap.toNat * total.toNat ≤ req.toNat * back.toNat) ∧ True := by ripsolve
