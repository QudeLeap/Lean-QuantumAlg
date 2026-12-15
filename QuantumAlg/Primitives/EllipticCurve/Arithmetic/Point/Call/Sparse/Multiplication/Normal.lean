/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Normal.Reference

/-!
# Actual normal-to-multiplication columns with complete original records

The actual native normal child's returned Store and literal path become
the next Call's input. Its original quantum data supply the numerical
domain internally. Every measured branch retains the original service
state, chronological history and Reference beside the independent product.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private lemma scratch_mask_free :
    physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys := by
  change physical.scratch.key ∉ [physical.results.mask.key]
  intro occupied
  have same := List.mem_singleton.mp occupied
  have shapes := CStorageRef.storageRef_shape_eq_of_key physical.scratch.toCStorageRef
    physical.results.mask.toCStorageRef same
  cases shapes

/-- The literal native path and returned Store feed the actual complete measured Call. -/
def normalCallOperator {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  let prepared := Record.stageBeforeLabel
    (physical.native (services := services) (Chain.Normal.program capacity))
    (physical.nativeRecord (services := services) (Chain.Normal.program capacity)) original
  branch physical environment Reference prepared path *
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (Chain.Normal.program capacity) environment original.1)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))

/-- The same original field input internally supplies both actual N sectors and every outcome. -/
lemma sparse_multiplication_normal_call_reference
    (prime : (Arithmetic.Sparse.modulus params).Prime)
    (input numerator : Fin (2 ^ capacity)) (control work : Bool) (address : Window.Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    let initial := Window.Enable.step capacity physical.stream physical.width physical.widthBound
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        physical.inversionWithin input numerator (control, (false, work)), (address, 0))
    HilbertOperator.applyVec
      (normalCallOperator physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Division.vector physical initial reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Division.vector physical
          (numericalLabel params physical.within (Chain.Normal.step capacity initial))
          reference := by
  intro initial
  let prepared := Record.stageBeforeLabel
    (physical.native (services := services) (Chain.Normal.program capacity))
    (physical.nativeRecord (services := services) (Chain.Normal.program capacity)) original
  have domain := sparse_multiplication_normal_seed_domain physical prime input numerator
    control work address inputBound numeratorBound
  have normal := Division.native_reference physical (Chain.Normal.program capacity)
    environment.quantum initial (Chain.Normal.step capacity initial)
    (Window.Normal.window_normal_program_apply environment.quantum initial) reference
  change HilbertOperator.applyVec
    (UnitaryOperator.prodTensor
      (physical.nativeOperator (Chain.Normal.program capacity) environment original.1)
      (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
    (Division.vector physical initial reference) =
      Division.vector physical (Chain.Normal.step capacity initial) reference at normal
  have actual := numerical_domain_reference physical (Chain.Normal.step capacity initial) domain
    (scratch_mask_free physical) environment prepared seed outcome reference
  exact HilbertOperator.applyVec_two_exact normal actual

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
