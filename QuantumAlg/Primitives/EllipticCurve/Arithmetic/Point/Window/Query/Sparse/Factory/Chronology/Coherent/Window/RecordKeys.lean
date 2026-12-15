/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Protection

/-! # The original arithmetic work record is disjoint from every retained Fourier cell -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Query.Sparse.Sequence Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private lemma old_write_key_ne_measurement_cell {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {shape : CShape} (write : CWriteRef ctx shape) (count : Nat) (index : Fin count) :
    write.key ≠ (MeasurementCells.reference ctx 2 count index).key := by
  intro equal
  have separate := MeasurementCells.reference_not_mem_liftInput 2
    (.storage write.toCStorageRef) count index
  rw [MeasurementCells.liftInput_storageKeys] at separate
  apply separate
  change (MeasurementCells.reference ctx 2 count index).key ∈ [write.key]
  rw [← equal]
  exact List.mem_singleton_self _

private lemma original_work_keys_avoid_measured_cell {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {capacity rowCount : Nat} (frame : Outer.Frame ctx capacity rowCount)
    (count : Nat) (index : Fin count) :
    ∀ key ∈ frame.workKeys, key ≠ (MeasurementCells.reference ctx 2 count index).key := by
  intro key written
  have different (shape : CShape) (write : CWriteRef ctx shape) :=
    old_write_key_ne_measurement_cell write count index
  simp only [Outer.Frame.workKeys, List.mem_cons, List.not_mem_nil, or_false] at written
  rcases written with first | second | third | fourth
  · exact fun equal => different _ frame.product (first.symm.trans equal)
  · exact fun equal => different _ frame.inverse (second.symm.trans equal)
  · exact fun equal => different _ frame.temporary (third.symm.trans equal)
  · exact fun equal => different _ frame.slope (fourth.symm.trans equal)

private lemma retained_point_work_avoids_result
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
    {ctx : RuntimeCtx .quantum} (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (totalBits : Nat) (position : BitPosition totalBits) :
    ∀ key ∈ (retainWindowBankData bank totalBits).frame.workKeys,
      key ∉ (CInputRef.storage
        (retainedWindowResults ctx totalBits position).toCStorageRef).storageKeys := by
  let count := retainedCellCount totalBits
  let lift := windowResultTransport ctx count
  have original : (retainWindowBankData bank totalBits).frame = bank.frame.transport lift := rfl
  have keys := (congrArg Outer.Frame.workKeys original).trans
    (Outer.Frame.workKeys_transport bank.frame lift)
  intro key written read
  have old : key ∈ bank.frame.workKeys := (congrArg (List.Mem key) keys).mp written
  have distinct := original_work_keys_avoid_measured_cell bank.frame count
    (windowResultIndex totalBits position) key old
  exact distinct (List.mem_singleton.mp read)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
