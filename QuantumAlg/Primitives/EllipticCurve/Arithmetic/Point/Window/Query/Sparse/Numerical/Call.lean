/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Domain

/-! # Actual sparse numerical call -/

/-! # Complete actual sparse-call branch numbers on the original good geometric event. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

private lemma actual_scratch_mask_free {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx) :
    physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys := by
  change physical.scratch.key ∉ [physical.results.mask.key]
  intro occupied
  have same := List.mem_singleton.mp occupied
  have shapes := CStorageRef.storageRef_shape_eq_of_key physical.scratch.toCStorageRef
    physical.results.mask.toCStorageRef same
  cases shapes

private lemma actual_call_vector_of_domain {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (state : Raw capacity) (domain : Call.Sparse.Division.numericalDomain physical state)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) (reference : Reference.Index) :
    HilbertOperator.applyVec
      (Call.Sparse.Division.branch (services := services) physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Call.Sparse.Division.vector physical state reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Call.Sparse.Division.vector physical
          (Call.Sparse.Division.numericalLabel physical state) reference := by
  have allowed : Call.Sparse.Division.admissible physical
      (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state) :=
    ⟨state, rfl, domain⟩
  ext row
  have action := Call.Sparse.Division.supported_column physical (actual_scratch_mask_free physical)
    environment original seed outcome
    (measuredEncodedBasis (QubitLayout.canonical _) physical.sameWires state, reference)
    allowed row
  have column := action.trans
    (congrArg (fun value : ℂ => NormalizedVector.invSqrt2 ^ capacity * value)
      (Call.Sparse.Division.target_column physical Reference state reference row))
  simpa only [Call.Sparse.Division.vector, HilbertOperator.applyVec_ket,
    PiLp.smul_apply, smul_eq_mul] using column

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The complete actual numerical Call vector on the original good geometric event. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

lemma original_good_actual_call_vector (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus)
    {Branch : Type} (count : Nat) (selection : Branch → Fin count → Bool)
    (addend : Fin count → curve.curve.GroupPoint) (offset : curve.curve.GroupPoint)
    (branch : Branch)
    (good : ExceptionalOffsetAveraging.Admissible count selection addend offset branch)
    (step : Fin count) (active : selection branch step = true)
    (first selectedPoint : AffinePoint curve.curve)
    (prefixValue : first.toGroupPoint = offset *
      ExceptionalOffsetAveraging.prefixMultiplier count selection addend branch step.val)
    (rowValue : selectedPoint.toGroupPoint = addend step)
    (control work : Bool) (address : Address)
    (selected : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
          (coordinateWord curve (first.y - selectedPoint.y))
          (control, (false, work)), (address, 0)) = true)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) (reference : Reference.Index) :
    let actual : Raw capacity :=
      Enable.step capacity physical.stream physical.width physical.widthBound
        (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
          physical.inversionWithin (coordinateWord curve (first.x - selectedPoint.x))
            (coordinateWord curve (first.y - selectedPoint.y))
            (control, (false, work)), (address, 0))
    HilbertOperator.applyVec
      (Call.Sparse.Division.branch (services := services) physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Call.Sparse.Division.vector physical actual reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Call.Sparse.Division.vector physical
          (Call.Sparse.Division.numericalLabel physical actual) reference := by
  intro actual
  have domain := original_good_enabled_domain params physical curve sameModulus count selection
    addend offset branch good step active first selectedPoint prefixValue rowValue
      control work address selected
  exact actual_call_vector_of_domain physical actual domain environment Reference original
    seed outcome reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Actual inactive Call columns retain the exact full-reset amplitude and label. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_inactive_actual_call_vector (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Address)
    (inactive : Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)), (address, 0)) = false)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Raw capacity) (outcome : Fin (2 ^ capacity)) (reference : Reference.Index) :
    let actual := Enable.step capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)), (address, 0))
    HilbertOperator.applyVec
      (Call.Sparse.Division.branch (services := services) physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Call.Sparse.Division.vector physical actual reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Call.Sparse.Division.vector physical
          (Call.Sparse.Division.numericalLabel physical actual) reference := by
  intro actual
  have domain := original_inactive_enabled_domain params physical input numerator control work
    address inactive
  exact actual_call_vector_of_domain physical actual domain environment Reference original
    seed outcome reference

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
