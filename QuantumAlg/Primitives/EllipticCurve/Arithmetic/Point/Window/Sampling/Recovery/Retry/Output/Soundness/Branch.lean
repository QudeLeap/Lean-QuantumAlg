/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Branch

/-! # The actual conditional retains a sound candidate from either selected execution arm -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit Query.Sparse.Source.PreparedReset

variable {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  (environment : (StoredWordInput.model services).Environment)
  (flag : CInputRef ctx .bit) {shape : CShape}
  (verified : CInputRef ctx shape) (certified : shape.Value → Prop)
  (keep retry : Circuit (StoredWordInput.model services) ctx ctx)
  {R : Register} {H : Type} [Fintype H]
  (state : State ctx R (services.HiddenState × H))

private abbrev candidateArm (choice : Bool) :=
  state.selectClassical (fun entry => (entry.1.read flag).toBool) choice

private def ConditionalArmHasProof : Prop :=
  ReadSupport (keep.execute environment R (candidateArm flag state true)) verified certified ∧
  ReadSupport (retry.execute environment R (candidateArm flag state false)) verified certified

private lemma conditional_arm_certified
    (correct : ConditionalArmHasProof environment flag verified certified keep retry state)
    (choice : Bool) :
    ReadSupport (Circuit.conditionalClassicalPart environment keep retry choice
      (candidateArm flag state choice)) verified certified := by
  let property := fun store : Store ctx => certified (store.read verified)
  cases choice with
  | false =>
    exact State.supported_store_mapHistory
      (retry.execute environment R (candidateArm flag state false)) (tagFalse (L := keep.Path))
      property correct.2
  | true =>
    exact State.supported_store_mapHistory
      (keep.execute environment R (candidateArm flag state true)) (tagTrue (R := retry.Path))
      property correct.1

private lemma conditional_preserves_certain_candidate
    (correct : ConditionalArmHasProof environment flag verified certified keep retry state) :
    ReadSupport ((Circuit.ifBit flag keep retry).execute environment R state) verified certified :=
  by
    intro returned positive
    by_contra wrong
    let density (choice : Bool) :=
      (Circuit.conditionalClassicalPart environment keep retry choice
        (candidateArm flag state choice)).block returned
    have zero (choice : Bool) : density choice = DensityOperator.zero _ := by
      exact rejected_block_zero _ returned (certified (returned.1.read verified))
        (conditional_arm_certified environment flag verified certified keep retry state
          correct choice returned) wrong
    have branches := Circuit.execute_ifBit_classical_block environment flag keep retry
      state returned
    have same := DensityOperator.ext (branches.trans (zero_density_fibers density zero))
    change 0 < (((Circuit.ifBit flag keep retry).execute environment R state).block returned).mass
      at positive
    rw [same, DensityOperator.zero_mass] at positive
    exact (lt_irrefl _ positive).elim

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
