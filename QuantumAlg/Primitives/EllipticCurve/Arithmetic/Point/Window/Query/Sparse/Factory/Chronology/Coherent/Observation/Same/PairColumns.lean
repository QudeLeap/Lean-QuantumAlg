/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Certificate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.TerminalColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReindexKernel

/-! # The measured kernel's own readout frequency indexes its actual pair of phase columns -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open scoped BigOperators

noncomputable section

private def relabel_column_operator {R : Register} {Raw Frequency Mask : Type}
    (operator : Raw → HilbertOperator R) (index : Raw ≃ Frequency × Mask)
    (frequency : Frequency) (mask : Mask) : HilbertOperator R :=
  operator (index.symm (frequency, mask))

private lemma attach_returned_fourier_column
    {R : Register} {Raw Returned Frequency Mask : Type}
    (operator : Raw → HilbertOperator R) (record : Raw → Returned)
    (index : Raw ≃ Frequency × Mask) (readout : Returned → Frequency)
    (amplitude : Mask → ℂ) (phase : Returned → ℂ) (fourier : Frequency → ℂ)
    (basis final : R.Index)
    (action : ∀ raw, ColumnPhaseLaw (operator raw) basis final (amplitude (index raw).2) 1
      (phase (record raw)))
    (frequencies : ∀ raw, readout (record raw) = (index raw).1)
    (terminal : ∀ returned, phase returned = fourier (readout returned))
    (frequency : Frequency) (mask : Mask) :
    RecordedColumn (relabel_column_operator operator index frequency mask) basis final
      (amplitude mask * fourier frequency) := by
  let raw := index.symm (frequency, mask)
  have pair : index raw = (frequency, mask) := index.apply_symm_apply (frequency, mask)
  have seen := (frequencies raw).trans (congrArg Prod.fst pair)
  have finish := (terminal (record raw)).trans (congrArg fourier seen)
  have sameWeight := congrArg (fun outcome => amplitude outcome.2) pair
  have ready := recorded_column_with_complete_phase (operator raw) basis final
    (amplitude (index raw).2) 1 (phase (record raw)) (fourier frequency)
    (action raw) rfl finish
  rw [sameWeight] at ready
  exact ready

variable {width : Nat} {R Output Reference : Register}
  {Returned Raw Mask : Type}
  (operator : Raw → HilbertOperator R) (record : Raw → Returned)
  (index : Raw ≃ Branch width × Mask)
  (basis final : BranchIndex width Reference → R.Index)
  (readout : Returned → Branch width)
  (arithmetic : Mask → ℂ)
  (after : BranchIndex width Reference → Returned → ℂ)

private lemma actual_reindexed_fourier_column
    (row : BranchIndex width Reference)
    (action : ∀ raw : Raw, ColumnPhaseLaw (operator raw) (basis row) (final row)
      (arithmetic (index raw).2) 1 (after row (record raw)))
    (terminal : ∀ returned : Returned, after row returned =
      readoutCoefficient width (readout returned) row.1)
    (frequencies : ∀ raw : Raw, readout (record raw) = (index raw).1) :
    RecordedFourierColumn basis (relabel_column_operator operator index)
      (fun _ mask => arithmetic mask) (fun _ _ => final) row := by
  intro frequency mask
  exact attach_returned_fourier_column operator record index readout arithmetic (after row)
    (fun actual => readoutCoefficient width actual row.1) (basis row) (final row)
    action frequencies terminal frequency mask

private def SameRetainedPairFiber (evaluate : Branch width → Output.Index)
    (left right : BranchIndex width Reference) : Prop :=
  ∀ row column : BranchIndex width Reference, (row = left ∨ row = right) →
    (column = left ∨ column = right) →
    (final row = final column ↔ evaluate row.1 = evaluate column.1 ∧ row.2 = column.2)

variable [Fintype Mask]

private def actual_reindexed_pair_numerical_columns
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    (left right : BranchIndex width Reference)
    (action : ∀ row : BranchIndex width Reference, row = left ∨ row = right → ∀ raw : Raw,
      ColumnPhaseLaw (operator raw) (basis row) (final row) (arithmetic (index raw).2) 1
        (after row (record raw)))
    (terminal : ∀ row : BranchIndex width Reference, row = left ∨ row = right →
      ∀ returned : Returned, after row returned = readoutCoefficient width (readout returned) row.1)
    (frequencies : ∀ raw : Raw, readout (record raw) = (index raw).1)
    (normalized : ∑ mask, ‖arithmetic mask‖ ^ 2 = 1)
    (fiber : SameRetainedPairFiber final evaluate left right) :
    PairNumericalColumns Mask evaluate event basis left right
      (relabel_column_operator operator index) where
  arithmetic _ mask := arithmetic mask
  label _ _ := final
  columns row allowed := actual_reindexed_fourier_column operator record index basis final
    readout arithmetic after row (action row allowed) (terminal row allowed) frequencies
  normalized _ := normalized
  fiber row column first last _ _ _ := fiber row column first last

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
