/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Allocation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Support
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame

/-! # Actual retained storage preserves the prepared blank basis and its typed inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution

noncomputable section

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {Reference : Register}
    {History : Type} [Fintype History]
    (source : State ctx Reference (model.HiddenState × History)) (count : Nat)

private def OriginalStoreReads
    (store : Store (MeasurementCells.context ctx 2 count)) : Prop :=
  ∃ original, 0 < (source.block original).mass ∧
    ∀ {shape : CShape} (input : CInputRef ctx shape),
      store.read (MeasurementCells.liftInput 2 input count) = original.1.read input

private lemma original_store_reads_write {written : CShape}
    (output : CWriteRef (MeasurementCells.context ctx 2 count) written)
    (free : ∀ {shape : CShape} (input : CInputRef ctx shape),
      output.key ∉ (MeasurementCells.liftInput 2 input count).storageKeys)
    (store : Store (MeasurementCells.context ctx 2 count)) (value : written.Value)
    (reads : OriginalStoreReads source count store) :
    OriginalStoreReads source count (store.write output value) := by
  obtain ⟨original, mass, agrees⟩ := reads
  exact ⟨original, mass, fun input =>
    (Store.read_write_of_not_mem_storageKeys store output value
      (MeasurementCells.liftInput 2 input count) (free input)).trans (agrees input)⟩

private lemma allocated_observed_basis_support {shape : CShape} (observed : CInputRef ctx shape)
    (label : shape.Value → ctx.register.Index)
    (retainedLabel : shape.Value → (MeasurementCells.context ctx 2 count).register.Index)
    (sameBasis : ∀ value, MeasurementCells.basisEquiv ctx 2 count (label value) =
      retainedLabel value)
    (supported : ∀ original basis reference, basis ≠ label (original.1.read observed) →
      (source.block original).matrix (basis, reference) (basis, reference) = 0)
    (environment : model.Environment) :
    let allocated := MeasurementCells.allocate (model := model) ctx 2 count
    let lifted := MeasurementCells.liftInput 2 observed count
    ∀ returned basis reference,
      ((allocated.execute environment Reference source).block returned).matrix
        (basis, reference) (basis, reference) ≠ 0 →
      OriginalStoreReads source count returned.1 ∧ basis = retainedLabel (returned.1.read lifted) :=
  by
    intro allocated lifted returned basis reference live
    let frame := MeasurementCells.basisEquiv ctx 2 count
    let before := frame.symm basis
    have same := frame.apply_symm_apply basis
    have incoming : ((allocated.execute environment Reference source).block returned).matrix
        (frame before, reference) (frame before, reference) ≠ 0 :=
      (congrArg (fun label => ((allocated.execute environment Reference source).block
        returned).matrix (label, reference) (label, reference)) same).symm ▸ live
    obtain ⟨original, store, nonzero⟩ :=
      live_allocated_source environment 2 source count returned before reference incoming
    have originalBasis : before = label (original.1.read observed) := by
      by_contra outside
      exact nonzero (supported original before reference outside)
    have reads : OriginalStoreReads source count returned.1 := by
      refine ⟨original, (source.block original).mass_pos_of_diagonal_ne_zero _ nonzero, ?_⟩
      intro field input
      rw [← store]
      exact MeasurementCells.read_pushStore_liftInput 2 count original.1 input
    refine ⟨reads, ?_⟩
    rw [show returned.1.read lifted = original.1.read observed by
      rw [← store]
      exact MeasurementCells.read_pushStore_liftInput 2 count original.1 observed]
    exact same.symm.trans ((congrArg frame originalBasis).trans (sameBasis _))

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
