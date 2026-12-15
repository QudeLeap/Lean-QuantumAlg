/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Encoded.BitGates.Hadamard.Coordinates

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Actual Seed preserves digit zero support in complete mixed and reference-correlated blocks -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution
open scoped BigOperators

namespace Query.Sparse.Source

/-- The same ordered-wire values agree after the real all-input Seed action. -/
private lemma actual_window_seed_digit_value {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (state : Raw capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1)) :
    (Seed.basis physical (actualWindowSeedStep physical state)
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire)).val =
      (Seed.basis physical state
        (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
          ctx.quantumLayout physical.sameWires
          (digitBit capacity stream width bounded index).wire)).val := by
  let bit := digitBit capacity stream width bounded index
  calc
    _ = (((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
        ((encoding capacity).encode (actualWindowSeedStep physical state))) bit.wire).val :=
      basisOfEqualWires_value _ _ physical.sameWires _ bit.wire
    _ = (finTwoEquiv.symm (bit.get (actualWindowSeedStep physical state))).val :=
      congrArg Fin.val (bit.targetBasisEquiv_first (actualWindowSeedStep physical state))
    _ = (finTwoEquiv.symm (bit.get state)).val :=
      congrArg (fun value : Bool => (finTwoEquiv.symm value).val)
        (actual_window_seed_digit_get physical state stream width bounded index)
    _ = (((QubitLayout.canonical (encoding capacity).width).basisEquiv.symm
        ((encoding capacity).encode state)) bit.wire).val :=
      (congrArg Fin.val (bit.targetBasisEquiv_first state)).symm
    _ = _ := (basisOfEqualWires_value _ _ physical.sameWires _ bit.wire).symm

/-- Every native input basis is covered; a zero digit cannot acquire a nonzero output digit. -/
private lemma actual_window_seed_matrix_avoids {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : OracleModel.empty.Interpretation)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1))
    (column row : ctx.register.Index)
    (zero : column
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire) = 0)
    (outside : row
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire) ≠ 0) :
    ((Seed.native physical).matrix environment) row column = 0 := by
  obtain ⟨input, rfl⟩ := actual_window_seed_basis_surjective physical column
  have retained : Seed.basis physical (actualWindowSeedStep physical input)
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire) =
      Seed.basis physical input
        (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
          ctx.quantumLayout physical.sameWires
          (digitBit capacity stream width bounded index).wire) :=
    Fin.ext (actual_window_seed_digit_value physical input stream width bounded index)
  have different : row ≠ Seed.basis physical (actualWindowSeedStep physical input) := by
    intro same
    subst row
    exact outside (retained.trans zero)
  have actual := UnitaryCircuit.equalWires_apply_encoded_ket_of_eq
    ctx.quantumLayout physical.sameWires (Seed.program physical) environment input
    (actualWindowSeedStep physical input) (actual_window_seed_all_inputs physical environment input)
  change ((Seed.native physical).matrix environment).applyVec
      (NormalizedVector.ket (R := ctx.register) (Seed.basis physical input)).vec =
    (NormalizedVector.ket (R := ctx.register)
      (Seed.basis physical (actualWindowSeedStep physical input))).vec at actual
  have coefficient := congrArg (fun vector : HilbertVector ctx.register => vector row) actual
  have vanished : (NormalizedVector.ket (R := ctx.register)
      (Seed.basis physical (actualWindowSeedStep physical input))).vec row = 0 := by
    exact (NormalizedVector.ket_apply
      (R := ctx.register) (Seed.basis physical (actualWindowSeedStep physical input)) row).trans
      (ite_eq_right different)
  exact (HilbertOperator.applyVec_ket
    ((Seed.native physical).matrix environment : HilbertOperator ctx.register)
    (Seed.basis physical input) row).symm.trans (coefficient.trans vanished)

private lemma support_matrix_mul_row_zero {Index : Type} [Fintype Index]
    (left right : Matrix Index Index ℂ) (allowed : Index → Prop)
    (support : ∀ row column, ¬allowed row → right row column = 0)
    (columns : ∀ column row, allowed column → ¬allowed row → left row column = 0)
    (row middle : Index) (outside : ¬allowed row) :
    (left * right) row middle = 0 := by
  classical
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun basis _ => ?_)
  by_cases selected : allowed basis
  · exact mul_eq_zero_of_left (columns basis row selected outside) _
  · exact mul_eq_zero_of_right _ (support basis middle selected)

/-- The complete conjugation preserves actual supported rows from its true matrix columns. -/
private lemma actual_density_unitary_supported_rows {R : Register}
    (operator : UnitaryOperator R) (density : DensityOperator R) (allowed : R.Index → Prop)
    (support : ∀ row column, ¬allowed row → density.matrix row column = 0)
    (columns : ∀ column row, allowed column → ¬allowed row → operator row column = 0) :
    ∀ row column, ¬allowed row →
      (DensityOperator.applyUnitary operator density).matrix row column = 0 := by
  classical
  intro row column outside
  rw [DensityOperator.applyUnitary_matrix, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro middle _
  have zero := support_matrix_mul_row_zero (operator : HilbertOperator R) density.matrix allowed
    support columns row middle outside
  exact mul_eq_zero_of_left zero _

/-- True unitary execution preserves physical support from its actual complete matrix columns. -/
private lemma actual_unitary_wire_supported {ctx : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (program : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (wire : Fin ctx.systemCount) (value : Fin (ctx.quantumLayout.wire wire).dimension)
    (columns : ∀ column row : ctx.register.Index, column wire = value → row wire ≠ value →
      (program.matrix environment.quantum) row column = 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : QuditShift.WireSupported wire value state) :
    QuditShift.WireSupported wire value
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) program).execute environment Reference state) := by
  classical
  intro result left right refLeft refRight outside
  rcases result with ⟨store, hidden, history, path⟩
  cases path
  have action := Circuit.execute_unitary_block (allowAllocation := false)
    environment state program store hidden history
  apply (congrArg (fun density : DensityOperator (ctx.register.prod Reference) =>
    density.matrix (left, refLeft) (right, refRight)) action).trans
  refine actual_density_unitary_supported_rows (R := ctx.register.prod Reference) _ _
    (fun basis => basis.1 wire = value) ?_ ?_ _ _ outside
  · intro row column absent
    exact supported (store, (hidden, history)) row.1 column.1 row.2 column.2 absent
  · intro column row selected absent
    change (program.matrix environment.quantum) row.1 column.1 *
      (1 : HilbertOperator Reference) row.2 column.2 = 0
    exact mul_eq_zero_of_left (columns column.1 row.1 selected absent) _

/-- The real Seed child preserves every original zero digit in the whole actual execution state. -/
private lemma actual_window_seed_supported {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (index : Fin (width + 1))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : QuditShift.WireSupported
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire) 0 state) :
    QuditShift.WireSupported
      (positionsOfEqualWires (QubitLayout.canonical (encoding capacity).width).toQuantum
        ctx.quantumLayout physical.sameWires
        (digitBit capacity stream width bounded index).wire) 0
      ((Seed.code (services := services) physical).execute environment Reference state) := by
  exact actual_unitary_wire_supported services environment (Seed.native physical) _ 0
    (actual_window_seed_matrix_avoids physical environment.quantum stream width bounded index)
    Reference state supported

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
