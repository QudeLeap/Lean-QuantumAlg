/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Seeded
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Tail
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Inactive.Label

/-!
# Actual complete multiplication branches on the original seeded input

The same full reset mask appears in its measured amplitude and in the
literal feedback operator. Their exact characters cancel for each actual
outcome before any density-matrix summation. The resulting independent
product label retains all original history, capacity systems and Reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section

open EncodedBit.WindowLookup (resultSetConstant)

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

private def branch {services : ClassicalOracleModel} {History : Type}
    (environment : (Control.model services).Environment) (Reference : Register)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :=
  Division.maskedBranch physical .multiplication environment Reference original path

/-- Each complete actual outcome has the independent full product and a mask-free amplitude. -/
lemma sparse_multiplication_active_branch_reference
    {services : ClassicalOracleModel} {History : Type}
    (data : Division.OrdinaryInput params capacity) (selected : data.flags.2.1 = true)
    (tail : Window.Address × Window.Extra capacity)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (branch physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Division.vector physical (Window.Enable.step capacity physical.stream physical.width
        physical.widthBound (data.seed, tail)) reference) =
      NormalizedVector.invSqrt2 ^ capacity •
        Division.vector physical (Window.Enable.step capacity physical.stream physical.width
          physical.widthBound
          (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
            data.intrinsicWithin data.input (product params data.within data.input data.numerator)
            data.flags, tail)) reference := by
  let value := product params data.within data.input data.numerator
  let saved := Inversion.Call.savedInitial (Arithmetic.Sparse.modulus params) capacity
    data.intrinsicWithin data.input data.numerator data.flags value
  let current := Window.Enable.step capacity physical.stream physical.width physical.widthBound
    (saved, tail)
  have fullY : Frame.numerator current.1 = data.numerator :=
    sparse_multiplication_saved_seeded_numerator (Arithmetic.Sparse.modulus params) capacity
      data.intrinsicWithin data.capacity_pos data.input data.numerator value data.flags
      physical.stream physical.width physical.widthBound tail
  have resetLabel := sparse_multiplication_full_reset_label capacity data.capacity_pos
    physical.stream physical.width physical.widthBound saved tail
  refine Division.reset_column physical .multiplication environment original seed outcome
    reference _ current _ data.numerator fullY
    (sparse_multiplication_seeded_before_reference physical data selected tail
      environment original.1 reference) ?_
  intro measured mask
  rw [resetLabel]
  have last := sparse_multiplication_active_tail_reference physical data selected tail separate
    environment measured outcome mask reference
  dsimp only at last
  rw [sparse_multiplication_recovered_result] at last
  exact last

/-- Every false-N outcome restores the entire original binary label and its Reference. -/
lemma sparse_multiplication_inactive_branch_reference
    {services : ClassicalOracleModel} {History : Type}
    (state : Window.Raw capacity) (cleanA : Frame.work1 state.1 = 0)
    (flags : Phase.Sparse.FlagsClean state.1)
    (disabled : (Frame.normalBit capacity).get state.1 = false)
    (pool : Inversion.SelectedCleanPool physical.inversionWithin
      (Window.Enable.step capacity physical.stream physical.width physical.widthBound state).1)
    (control : (Window.Enable.step capacity physical.stream physical.width
      physical.widthBound state).1.1.1.1.control = false)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (seed : Window.Raw capacity) (outcome : Fin (2 ^ capacity))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (branch physical environment Reference original
        (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
          physical.sameWires (Window.resultWord (Nat.le_refl capacity) .numerator) outcome seed))
      (Division.vector physical state reference) =
      NormalizedVector.invSqrt2 ^ capacity • Division.vector physical state reference := by
  let value := Frame.numerator state.1
  let current := (Inversion.Call.withSavedWord value state.1, state.2)
  let cleared := resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) 0 current
  obtain ⟨zero, afterFlags, normal, afterPool, afterControl, afterNormal, saved, restored⟩ :=
    sparse_multiplication_inactive_reset_properties (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin (Phase.Enable.capacity_pos params physical.within)
      physical.stream physical.width physical.widthBound state cleanA flags disabled pool control
  refine Division.reset_column physical .multiplication environment original seed outcome
    reference state current state value (Division.saved_numerator value state.1)
    (sparse_multiplication_before_inactive_reference physical environment original.1
      state cleanA flags disabled reference) ?_
  intro measured mask
  have last := sparse_multiplication_inactive_tail_reference physical cleared zero afterFlags
    normal afterPool afterControl afterNormal separate environment measured outcome mask reference
  rw [saved, restored] at last
  exact last

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
