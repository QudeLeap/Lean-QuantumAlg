/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Zero
import all QuantumAlg.Core.Execution.Basis.Seeded.Record
import all QuantumAlg.Core.Execution.Reference.Unitary

/-!
# Complete stored-coordinate support after the actual paid load

Every output classical block is supported on the full affine blank read from
that same output Store. Hidden service values, prior history and the actual
copy-and-correction path remain distinct. The input zero support is the one
established by physical preparation; no purity or normalization is required.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Stored

open Execution
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma unitary_seed_diagonal_zero {R Reference : Register}
    (density : DensityOperator (R.prod Reference)) (unitary : UnitaryOperator R)
    (initial final row : R.Index) (reference : Reference.Index)
    (supported : ∀ basis, basis ≠ initial →
      density.matrix (basis, reference) (basis, reference) = 0)
    (column : unitary.applyVec (NormalizedVector.ket initial).vec =
      (NormalizedVector.ket final).vec)
    (outside : row ≠ final) :
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor unitary (1 : UnitaryOperator Reference)) density).matrix
        (row, reference) (row, reference) = 0 := by
  have zero : unitary row initial = 0 := by
    have entry := congrArg (fun vector : HilbertVector R => vector row) column
    change HilbertOperator.applyVec (unitary : HilbertOperator R)
      (NormalizedVector.ket initial).vec row = NormalizedVector.ket final row at entry
    simpa only [HilbertOperator.applyVec_ket, NormalizedVector.ket_apply,
      ite_eq_right outside] using entry
  rw [DensityOperator.localUnitary_block, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro last _
  have product : ((unitary : HilbertOperator R) *
      density.matrix.submatrix (fun basis => (basis, reference))
        (fun basis => (basis, reference))) row last = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro first _
    by_cases selected : first = initial
    · subst first
      rw [zero, zero_mul]
    · rw [Matrix.submatrix_apply,
        DensityOperator.row_zero_of_diagonal_zero density (first, reference)
          (supported first selected) (last, reference), mul_zero]
  rw [product, zero_mul]

variable {ctx : RuntimeCtx .quantum} {capacity : Nat}
  (physical : QubitLayout (encoding capacity).width)
  (sameWires : physical.toQuantum.wires =
    ctx.quantumLayout.wires)

/-- The same complete raw label in the physical caller's ordered wire coordinates. -/
def basis (state : Raw capacity) : ctx.register.Index :=
  basisOfEqualWires physical.toQuantum
    ctx.quantumLayout sameWires
    (physical.basisEquiv.symm
      ((encoding capacity).encode state))

/-- Both full values are taken from the actual current Store, without changing circuit syntax. -/
def loadedBasis (x y : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx) :
    ctx.register.Index :=
  basis physical sameWires
    (Inversion.Normal.Readout.blank capacity (value x store) (value y store)
      (false, (false, false)), (0, 0))

lemma operator_zero (x y : CInputRef ctx (.unsignedWord capacity)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) :
    (operator physical sameWires x y store
      environment).applyVec
        (NormalizedVector.ket (basis physical sameWires (zeroRaw capacity))).vec =
        (NormalizedVector.ket (loadedBasis physical sameWires x y store)).vec := by
  have actual := UnitaryCircuit.Realizes.equalWires_apply_encoded_ket ctx.quantumLayout
    sameWires
    (EncodedBit.WindowLookup.wordXProgram_realizes physical .empty (word capacity)
      (word_distinct capacity) (constant (value x store) (value y store)) environment)
    (zeroRaw capacity)
  change (operator physical sameWires x y store environment).applyVec
    (NormalizedVector.ket (basis physical sameWires (zeroRaw capacity))).vec =
      (NormalizedVector.ket (basis physical sameWires
        (step (value x store) (value y store) (zeroRaw capacity)))).vec at actual
  rw [step_zeroRaw] at actual
  exact actual

variable (bank : OwnedBank ctx)
  (positions : Fin (capacity + capacity) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire
      ((word capacity).bit index).wire = bank.layout.wire (positions index))
  (x y : CInputRef ctx (.unsignedWord capacity)) (services : ClassicalOracleModel)

/-- Every complete output block is supported on its own stored full affine-coordinate label. -/
lemma code_loaded_diagonal
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (seeded : BasisSeeded.Holds (basis physical sameWires (zeroRaw capacity)) state)
    (result : Store ctx × (services.HiddenState ×
      (History × (code bank physical
        positions placement x y services).Path)))
    (row : ctx.register.Index) (reference : Reference.Index)
    (outside : row ≠ loadedBasis physical sameWires x y result.1) :
    (((code bank physical
      positions placement x y services).execute environment Reference state).block result).matrix
        (row, reference) (row, reference) = 0 := by
  obtain ⟨path, execution⟩ := code_execute bank
    physical positions placement sameWires
    x y services environment
  have blocks := congrArg
    (fun output : State ctx Reference (services.HiddenState ×
        (History × (code bank physical
          positions placement x y services).Path)) =>
      (output.block result).matrix (row, reference) (row, reference))
    (execution Reference state)
  refine blocks.trans ?_
  rw [ExecutionState.mapClassical_block_matrix, Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro original _
  by_cases selected :
      (original.1, (original.2.1, (original.2.2, path original.1))) = result
  · simp only [ite_eq_left selected, ExecutionState.applyUnitary_block]
    have sameStore : original.1 = result.1 := congrArg Prod.fst selected
    exact unitary_seed_diagonal_zero (state.block original)
      (operator physical sameWires
        x y original.1 environment.quantum)
      (basis physical sameWires (zeroRaw capacity))
      (loadedBasis physical sameWires x y original.1) row reference
      (fun basis absent => BasisSeeded.block_diagonal_zero _ state seeded original
        basis absent reference)
      (operator_zero physical sameWires x y original.1 environment.quantum)
      (by simpa only [sameStore] using outside)
  · simp only [ite_eq_right selected, Matrix.zero_apply]

end

end Stored

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
