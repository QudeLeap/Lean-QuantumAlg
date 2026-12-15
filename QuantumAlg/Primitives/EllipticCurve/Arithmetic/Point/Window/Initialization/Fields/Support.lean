/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.WordPair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields.Blank
import all QuantumAlg.Core.Base.State.Density.BasisSupport
import all QuantumAlg.Core.Execution.Reference.Unitary

/-!
# Complete correlated support after low-coordinate paid loading

The actual paid two-source circuit sends a zero-coordinate window to the
blank described by its returned Store. Its surrounding prefix may contain
arbitrary quantum data correlated with the window, the reference, and the
classical history. The complete execution map and every copy path remain
those of the original paid parallel mask.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization

namespace Fields

open Execution
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma unitary_image_diagonal_zero {R Reference : Register}
    (density : DensityOperator (R.prod Reference)) (unitary : UnitaryOperator R)
    (allowed : R.Index → Prop) (row : R.Index) (reference : Reference.Index)
    (supported : ∀ basis, ¬allowed basis →
      density.matrix (basis, reference) (basis, reference) = 0)
    (columns : ∀ basis, allowed basis → unitary row basis = 0) :
    (DensityOperator.applyUnitary
      (UnitaryOperator.prodTensor unitary (1 : UnitaryOperator Reference)) density).matrix
        (row, reference) (row, reference) = 0 := by
  classical
  rw [DensityOperator.localUnitary_block, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro last _
  have product : ((unitary : HilbertOperator R) *
      density.matrix.submatrix (fun basis => (basis, reference))
        (fun basis => (basis, reference))) row last = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro first _
    by_cases present : allowed first
    · rw [columns first present, zero_mul]
    · rw [Matrix.submatrix_apply,
        DensityOperator.row_zero_of_diagonal_zero density (first, reference)
          (supported first present) (last, reference), mul_zero]
  rw [product, zero_mul]

variable {ctx : RuntimeCtx .quantum} {fieldWidth capacity : Nat}
  (within : fieldWidth ≤ capacity) {Prefix : Type} (leadingEncoding : BinaryLabelEncoding Prefix)
  (physical : QubitLayout (BinaryLabelEncoding.prod leadingEncoding (encoding capacity)).width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (flags : Frame.Controls) (suffix : Address × Extra capacity)

/-- Only the complete window is fixed; every surrounding prefix basis value remains allowed. -/
def BlankBasis (row : ctx.register.Index) : Prop :=
  ∃ saved : Prefix, row = basis leadingEncoding physical sameWires
    (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix))

/-- The complete output window uses the two actual returned Store values. -/
def LoadedBasis (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (row : ctx.register.Index) : Prop :=
  ∃ saved : Prefix, row = basis leadingEncoding physical sameWires
    (saved, (Inversion.Normal.Readout.blank capacity
      (extend within (Gate.ClassicalMask.WordPair.value x store))
      (extend within (Gate.ClassicalMask.WordPair.value y store)) flags, suffix))

variable (allowed : Prefix → Prop)

/-- Complete blank support with an arbitrary predicate on the surrounding prefix basis. -/
def BlankBasisWith (row : ctx.register.Index) : Prop :=
  ∃ saved : Prefix, allowed saved ∧ row = basis leadingEncoding physical sameWires
    (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix))

/-- The actual loaded Window preserves the same predicate on its surrounding prefix basis. -/
def LoadedBasisWith (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (row : ctx.register.Index) : Prop :=
  ∃ saved : Prefix, allowed saved ∧ row = basis leadingEncoding physical sameWires
    (saved, (Inversion.Normal.Readout.blank capacity
      (extend within (Gate.ClassicalMask.WordPair.value x store))
      (extend within (Gate.ClassicalMask.WordPair.value y store)) flags, suffix))

lemma blankBasisWith_true (row : ctx.register.Index) :
    BlankBasisWith leadingEncoding physical sameWires flags suffix (fun _ => True) row ↔
      BlankBasis leadingEncoding physical sameWires flags suffix row := by
  simp only [BlankBasisWith, BlankBasis, true_and]

lemma loadedBasisWith_true (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (row : ctx.register.Index) :
    LoadedBasisWith within leadingEncoding physical sameWires flags suffix
      (fun _ => True) x y store row ↔
      LoadedBasis within leadingEncoding physical sameWires flags suffix x y store row := by
  simp only [LoadedBasisWith, LoadedBasis, true_and]

/-- A singleton prefix predicate fixes the entire blank basis, rather than only the Window. -/
lemma blankBasisWith_eq (saved : Prefix) (row : ctx.register.Index) :
    BlankBasisWith leadingEncoding physical sameWires flags suffix
      (fun value => value = saved) row ↔
      row = basis leadingEncoding physical sameWires
        (saved, (Inversion.Normal.Readout.blank capacity 0 0 flags, suffix)) := by
  constructor
  · rintro ⟨value, same, result⟩
    simpa only [same] using result
  · intro same
    exact ⟨saved, rfl, same⟩

/-- A singleton predicate fixes the entire loaded basis, including its unchanged prefix. -/
lemma loadedBasisWith_eq (saved : Prefix) (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (row : ctx.register.Index) :
    LoadedBasisWith within leadingEncoding physical sameWires flags suffix
      (fun value => value = saved) x y store row ↔
      row = basis leadingEncoding physical sameWires
        (saved, (Inversion.Normal.Readout.blank capacity
          (extend within (Gate.ClassicalMask.WordPair.value x store))
          (extend within (Gate.ClassicalMask.WordPair.value y store)) flags, suffix)) := by
  constructor
  · rintro ⟨value, same, result⟩
    simpa only [same] using result
  · intro same
    exact ⟨saved, rfl, same⟩

/-- Forgetting a prefix restriction retains the complete blank Window statement. -/
lemma blankBasisWith_forget {leadingEncoding : BinaryLabelEncoding Prefix}
    {physical : QubitLayout (BinaryLabelEncoding.prod leadingEncoding (encoding capacity)).width}
    {sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires}
    {flags : Frame.Controls} {suffix : Address × Extra capacity} {allowed : Prefix → Prop}
    {row : ctx.register.Index}
    (inside : BlankBasisWith leadingEncoding physical sameWires flags suffix allowed row) :
    BlankBasis leadingEncoding physical sameWires flags suffix row := by
  obtain ⟨saved, _permitted, same⟩ := inside
  exact ⟨saved, same⟩

/-- Forgetting a prefix restriction retains the actual loaded coordinates and complete Window. -/
lemma loadedBasisWith_forget {within : fieldWidth ≤ capacity}
    {leadingEncoding : BinaryLabelEncoding Prefix}
    {physical : QubitLayout (BinaryLabelEncoding.prod leadingEncoding (encoding capacity)).width}
    {sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires}
    {flags : Frame.Controls} {suffix : Address × Extra capacity} {allowed : Prefix → Prop}
    {x y : CInputRef ctx (.unsignedWord fieldWidth)} {store : Store ctx}
    {row : ctx.register.Index}
    (inside : LoadedBasisWith within leadingEncoding physical sameWires flags suffix
      allowed x y store row) :
    LoadedBasis within leadingEncoding physical sameWires flags suffix x y store row := by
  obtain ⟨saved, _permitted, same⟩ := inside
  exact ⟨saved, same⟩

private lemma operator_image_zero_with_prefix (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (environment : OracleModel.empty.Interpretation)
    (row source : ctx.register.Index)
    (inside : BlankBasisWith leadingEncoding physical sameWires flags suffix allowed source)
    (outside : ¬LoadedBasisWith within leadingEncoding physical sameWires flags suffix
      allowed x y store row) :
    Gate.ClassicalMask.WordPair.operator physical (prefixedWord within leadingEncoding) sameWires
      (prefixedWord_distinct within leadingEncoding) x y store environment row source = 0 := by
  obtain ⟨saved, permitted, rfl⟩ := inside
  have different : row ≠ basis leadingEncoding physical sameWires
      (saved, (Inversion.Normal.Readout.blank capacity
        (extend within (Gate.ClassicalMask.WordPair.value x store))
        (extend within (Gate.ClassicalMask.WordPair.value y store)) flags, suffix)) :=
    fun same => outside ⟨saved, permitted, same⟩
  have column := operator_blank within leadingEncoding physical sameWires x y store environment
    saved flags suffix
  have entry := congrArg (fun vector : HilbertVector ctx.register => vector row) column
  simpa only [UnitaryOperator.applyVec, HilbertOperator.applyVec_ket,
    NormalizedVector.ket_apply, ite_eq_right different] using entry

private lemma operator_image_zero (x y : CInputRef ctx (.unsignedWord fieldWidth))
    (store : Store ctx) (environment : OracleModel.empty.Interpretation)
    (row source : ctx.register.Index)
    (inside : BlankBasis leadingEncoding physical sameWires flags suffix source)
    (outside : ¬LoadedBasis within leadingEncoding physical sameWires flags suffix x y store row) :
    Gate.ClassicalMask.WordPair.operator physical (prefixedWord within leadingEncoding) sameWires
      (prefixedWord_distinct within leadingEncoding) x y store environment row source = 0 := by
  exact operator_image_zero_with_prefix within leadingEncoding physical sameWires flags suffix
    (fun _ => True) x y store environment row source
    (by simpa only [blankBasisWith_true] using inside)
    (by simpa only [loadedBasisWith_true] using outside)

variable (bank : OwnedBank ctx)
  (positions : Fin (fieldWidth + fieldWidth) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((prefixedWord within leadingEncoding).bit index).wire =
      bank.layout.wire (positions index))
  (x y : CInputRef ctx (.unsignedWord fieldWidth)) (services : ClassicalOracleModel)

/-- Every complete output block has its actual affine window support, with arbitrary prefix data. -/
lemma code_loaded_diagonal_with_prefix
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ original row reference,
      ¬BlankBasisWith leadingEncoding physical sameWires flags suffix allowed row →
        (state.block original).matrix (row, reference) (row, reference) = 0)
    (result : Store ctx × (services.HiddenState × (History ×
      (Gate.ClassicalMask.WordPair.code bank physical (prefixedWord within leadingEncoding)
        positions placement x y services).Path)))
    (row : ctx.register.Index) (reference : Reference.Index)
    (outside :
      ¬LoadedBasisWith within leadingEncoding physical sameWires flags suffix
        allowed x y result.1 row) :
    (((Gate.ClassicalMask.WordPair.code bank physical (prefixedWord within leadingEncoding)
      positions placement x y services).execute environment Reference state).block result).matrix
        (row, reference) (row, reference) = 0 := by
  obtain ⟨path, execution⟩ := Gate.ClassicalMask.WordPair.code_execute bank physical
    (prefixedWord within leadingEncoding) positions placement sameWires
    (prefixedWord_distinct within leadingEncoding)
    x y services environment
  have blocks := congrArg
    (fun output : State ctx Reference (services.HiddenState × (History ×
        (Gate.ClassicalMask.WordPair.code bank physical (prefixedWord within leadingEncoding)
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
    apply unitary_image_diagonal_zero (state.block original)
      (Gate.ClassicalMask.WordPair.operator physical (prefixedWord within leadingEncoding) sameWires
        (prefixedWord_distinct within leadingEncoding) x y original.1 environment.quantum)
      (BlankBasisWith leadingEncoding physical sameWires flags suffix allowed) row reference
    · exact fun source absent => supported original source reference absent
    · intro source inside
      exact operator_image_zero_with_prefix within leadingEncoding physical sameWires flags suffix
        allowed x y
        original.1 environment.quantum row source inside
        (by simpa only [sameStore] using outside)
  · simp only [ite_eq_right selected, Matrix.zero_apply]

/-- Arbitrary surrounding prefix data is the unrestricted predicate specialization. -/
lemma code_loaded_diagonal
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ original row reference,
      ¬BlankBasis leadingEncoding physical sameWires flags suffix row →
        (state.block original).matrix (row, reference) (row, reference) = 0)
    (result : Store ctx × (services.HiddenState × (History ×
      (Gate.ClassicalMask.WordPair.code bank physical (prefixedWord within leadingEncoding)
        positions placement x y services).Path)))
    (row : ctx.register.Index) (reference : Reference.Index)
    (outside :
      ¬LoadedBasis within leadingEncoding physical sameWires flags suffix x y result.1 row) :
    (((Gate.ClassicalMask.WordPair.code bank physical (prefixedWord within leadingEncoding)
      positions placement x y services).execute environment Reference state).block result).matrix
        (row, reference) (row, reference) = 0 := by
  exact code_loaded_diagonal_with_prefix within leadingEncoding physical sameWires flags suffix
    (fun _ => True) bank positions placement x y services environment Reference state
    (by simpa only [blankBasisWith_true] using supported) result row reference
    (by simpa only [loadedBasisWith_true] using outside)

end

end Fields

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Initialization
