/-
  Checked link from the certified OPTIMISED IR to the program's bytes.
  Trusted: the Lean kernel, lean-svm's definitions of `IRHalts` (IR run), `RawOutcome` (run of the
  .text bytes) and `RuntimeInputContract` (how the runtime lays out the input).
  Not used: `SourceCorrespondenceOn`, `MatcherFrontendTcb`, `NamedFrontendTcb`, `BoundaryAddrsInAccountMem`.
-/
import LeanSVM.Svm.Chain
import LeanSVM.Compiler.StrictElfDischargeCursor

namespace Ripsolve
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Svm
open LowerObservation ExecutionContract ProgramRefinement ProgramMachine EntrypointSemantics
open ProgramEndToEnd CertifiedEmission RuntimeHostSafety StrictElfDischarge CertifiedAdmissibility StrictElfDischargeCursor SBPF.AssembleBridge

/-- What the transaction runtime provides: serialized input, start of the stack, constants in place. -/
structure Starts (c : FullCursorReplayCertificate) (x : Input) (s : SvmState) : Prop where
  input : RuntimeInputContract x s
  sp : x.initStackSp = sbpfInitStackSp
  roBase : x.rodataBase = if c.optReplay.optProg.rodata.size > 0 then 8 else 0
  ro : RodataMirror x.initMem x.rodataBase c.optReplay.optProg.rodata
  cpi : HostRespectsPrivate
    (cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp)
    x.hostState.cpiHandler x.hostState.cpiReturnDataHandler

/-- A halting run of the certified IR IS the outcome of the .text bytes: same return code, same
account memory, no trap, and no other outcome. -/
theorem raw_of_ir (c : FullCursorReplayCertificate) (hAsm : c.checkAsmBridge = true)
    {x : Input} {s : SvmState} (h : Starts c x s) {y : Output}
    (hy : IRHalts c.optReplay.optProg x y) {post : SvmState}
    (hpost : ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → y.finalMem a = post.mem a) :
    RawOutcome c.elfReplay.textChunk.bytes c.optReplay.optProg.rodata x y.retCode post := by
  simp only [FullCursorReplayCertificate.checkAsmBridge, Bool.and_eq_true, decide_eq_true_eq] at hAsm
  let priv := cursorSpillPriv c.optReplay.optProg c.cursorBundle.frame c.machineReplay sbpfInitStackSp
  let x' : Input := { x with privateRegion := priv }
  have hr : RuntimeInputContract x' s := h.input.with_privateRegion priv c.cursorSpillPriv_below_acc
  have hin : CursorRuntimeInput c x' :=
    { spEq := h.sp, privEq := by show priv = cursorSpillPriv _ _ _ x.initStackSp; rw [h.sp]
      rodata := h.ro, roBound := by show x.rodataBase.toNat + _ ≤ _; rw [h.roBase]; exact hAsm.2
      cpiPriv := by show HostRespectsPrivate (cursorSpillPriv _ _ _ x.initStackSp) _ _; rw [h.sp]; exact h.cpi }
  obtain ⟨z, hz, hret, _, hmem⟩ := validateMachineProgram_sound _ _ _ x' y
    (c.hMachLink ▸ c.machineReplay.validateMachineProgram)
    (machineAdmissible_of_runtime (c.toRuntimeAdmissibility hr hin)) hy
  have hw : MachineHalts c.machineReplay.whole c.optReplay.optProg.rodata x' z := by
    rwa [show c.machineReplay.whole = certifiedInsns c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) from c.hMachLink ▸ c.machineReplay.hWhole]
  obtain ⟨s0, sN, hIn, hRun, hOut⟩ := hw
  refine RawOutcome.of_machineHalts (ElfReplay.assemble_of_replay c.elfReplay)
    hAsm.1.1.1.1 hAsm.1.1.1.2 hAsm.1.1.2 hAsm.1.2 h.roBase ⟨s0, sN, hIn, hRun, hOut⟩ hret.symm ?_
  intro a ha
  have hv : ¬ x'.privateRegion a := fun hp => Nat.not_lt.mpr ha (hr.observableAccounts a hp)
  exact (hmem a hv).symm.trans (hpost a ha)

end Ripsolve
#print axioms Ripsolve.raw_of_ir
