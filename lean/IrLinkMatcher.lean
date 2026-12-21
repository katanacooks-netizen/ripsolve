/- `raw_of_ir` for the certified matcher.so: no certificate premise left, only the runtime's `Starts`. -/
import IrLink
import Percolator.Matchers.Proofs.CertBytes.FullCert
namespace Ripsolve
open LeanSVM LeanSVM.Compiler LeanSVM.Svm LowerObservation Percolator.Matchers.Proofs.CertBytes

theorem matcher_raw_of_ir {x : Input} {s : SvmState} (h : Starts fullCert x s) {y : Output}
    (hy : IRHalts fullCert.optReplay.optProg x y) {post : SvmState}
    (hpost : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = post.mem a) :
    RawOutcome fullCert.elfReplay.textChunk.bytes fullCert.optReplay.optProg.rodata x y.retCode post :=
  raw_of_ir fullCert (by decide +kernel) h hy hpost

/-- Every transaction the runtime can hand to the program meets `Starts`. -/
theorem matcher_starts {x : Input} {s : SvmState}
    (h : ChainExecSpec fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler) s x) :
    Starts fullCert x s := by
  obtain ⟨_, _, _, _, _, cpi, hs, hr, hsp, hro, hmir, hc⟩ := h
  refine ⟨hr, hsp, hro, hro ▸ hmir, ?_⟩
  have hh : x.hostState = s.toMeta := hr.inputRep.2.2
  have h1 : x.hostState.cpiHandler = defaultCpiHandler := by rw [hh, hs]; exact hc
  have h2 : x.hostState.cpiReturnDataHandler = fun _ _ => none := by rw [hh, hs]; rfl
  rw [h1, h2]
  exact LeanSVM.Compiler.RuntimeCpiPrivacy.defaultCpiHandler_respects_private _
end Ripsolve
#print axioms Ripsolve.matcher_raw_of_ir
#print axioms Ripsolve.matcher_starts
