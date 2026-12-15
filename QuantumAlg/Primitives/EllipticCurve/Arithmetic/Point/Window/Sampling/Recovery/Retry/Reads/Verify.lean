/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.VerifierFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Accepted

/-! # The actual stored-order verifier preserves the borrowed legal group input -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open QuantumAlg.Execution ClassicalRoutines.FiniteCyclicDLP.RawRecovery

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width capacity : Nat}
  (environment : model.Environment) (witness : EllipticCurve.Input.Witness width capacity)

private def KeepsLegalInput {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {shape : CShape} (code : Circuit model ctx ctx) (environment : model.Environment)
    (input : CInputRef ctx shape) (allowed : shape.Value → Prop) : Prop :=
  ∀ (R : Register) {H : Type} [Fintype H] (state : State ctx R (model.HiddenState × H)),
    (∀ entry, 0 < (state.block entry).mass → allowed (entry.1.read input)) →
    ∀ returned, 0 < ((code.execute environment R state).block returned).mass →
      allowed (returned.1.read input)

private lemma keeps_legal_from_record {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {shape : CShape} (code : Circuit model ctx ctx) (environment : model.Environment)
    (input : CInputRef ctx shape) (allowed : shape.Value → Prop)
    (record : Store ctx × model.HiddenState → (Store ctx × model.HiddenState) × code.Path)
    (equation : ∀ (R : Register) {H : Type} [Fintype H]
      (state : State ctx R (model.HiddenState × H)),
      code.execute environment R state = state.mapClassical (fun entry =>
        let result := record (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (preserve : ∀ entry, allowed (entry.1.read input) →
      (record entry).1.1.read input = entry.1.read input) :
    KeepsLegalInput code environment input allowed := by
  intro R H _ state legal returned positive
  rw [equation] at positive
  obtain ⟨original, recorded, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  have earlier := legal original live
  have resulting := preserve (original.1, original.2.1) earlier
  have confirmed : (record (original.1, original.2.1)).1.1 = returned.1 :=
    congrArg Prod.fst recorded
  rw [← confirmed, resulting]
  exact earlier

private lemma recoverAndVerifyStored_keeps_legal_input
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (ok : CWriteRef ctx .bit) (selected : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruct : CWriteRef ctx .bit) (output : CWriteRef ctx (PointShape width))
    (decision : CWriteRef ctx .bit)
    (free : storedCheckFree input ok selected reconstruct output decision) :
    let code := recoverAndVerifyStored (model := model) input sample ok selected reconstruct
      output decision
    KeepsLegalInput code environment input (EllipticCurve.Input.valid witness) := by
  intro code
  obtain ⟨record, executes, stable⟩ :=
    recover_and_verify_retains_observed_read environment witness input input sample ok selected
      reconstruct output decision free free.2
  exact keeps_legal_from_record code environment input _ record executes stable

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
