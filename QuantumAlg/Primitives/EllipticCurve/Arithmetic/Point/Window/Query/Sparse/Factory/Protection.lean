module
import all
  QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Frame
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame.Retained
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Rows.Protection
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Retained

/-! # Actual Factory offset protection through fresh table outputs and persistent work -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame
open Execution ClassicalWorkspace
noncomputable section

def workKeys {kind : ProblemKind} {ctx : RuntimeCtx kind} {width rowCount : Nat}
    (frame : Frame ctx width rowCount) : List StorageKey :=
  [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key]

lemma workKeys_transport {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width rowCount : Nat} (frame : Frame outer width rowCount) (lift : Transport outer inner) :
    (frame.transport lift).workKeys = frame.workKeys := by
  simp only [workKeys, transport, Transport.liftWrite_key]

lemma workKeys_subset_keyAt {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width rowCount : Nat} (frame : Frame ctx width rowCount) :
    frame.workKeys ⊆ List.ofFn frame.keyAt := by
  simp only [workKeys, keyAt, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  intro key member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
  tauto

lemma retained_workKeys_avoid_original {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (width rowCount : Nat) {shape : CShape} (input : CInputRef ctx shape) :
    let frame := ofRetainedCells (RetainedCells.references ctx (sharedShapes width rowCount))
      (RetainedCells.references_keys_nodup ctx (sharedShapes width rowCount))
    ∀ key ∈ frame.workKeys,
      key ∉ ((RetainedCells.transport ctx
        (sharedShapes width rowCount)).liftInput input).storageKeys := by
  intro frame key member
  have inside : key ∈ List.ofFn frame.keyAt := workKeys_subset_keyAt frame member
  obtain ⟨index, same⟩ := List.mem_ofFn.mp inside
  rw [← same]
  exact retained_key_avoids_original ctx width (rowCount := rowCount) input index

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame
open Execution ClassicalWorkspace
noncomputable section

lemma tableFrame_outputKeys_avoids_original {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width length rowCount : Nat} (frame : Frame outer width rowCount)
    (lift : Transport outer inner) (cells : Cells inner (tableShapes width length))
    (distinct : cells.Distinct) (separated : cells.TransportSeparated lift) (row : Fin rowCount)
    {shape : CShape} (observed : CInputRef outer shape)
    (workFree : ∀ key ∈ frame.workKeys, key ∉ observed.storageKeys) :
    ∀ key ∈ (frame.tableFrame lift cells distinct separated row).outputKeys,
      key ∉ (lift.liftInput observed).storageKeys := by
  intro key written
  have writes : key ∈
      [((arraysOfCells cells distinct).x).key, ((arraysOfCells cells distinct).y).key,
        ((arraysOfCells cells distinct).c).key, ((arraysOfCells cells distinct).d).key,
        ((arraysOfCells cells distinct).e).key] ++
        [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key] := by
    simpa only [tableFrame, TableFrame.outputKeys, transport, work, Transport.liftWrite_key,
      List.cons_append, List.nil_append] using written
  rcases List.mem_append.mp writes with fresh | persistent
  · rw [arraysOfCells_keys] at fresh
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem cells lift separated fresh observed
  · rw [Transport.liftInput_storageKeys]
    exact workFree key persistent

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Frame

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
noncomputable section

lemma original_factory_work_avoids_offset (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = []) :
    ∀ key ∈ (Factory.Prepared.tableFrame base width scalarWidth baseCount empty).workKeys,
      key ∉ (Factory.Prepared.offsetRead base width scalarWidth baseCount empty).storageKeys := by
  unfold Factory.Prepared.tableFrame Factory.Prepared.offsetRead
  rw [WindowTables.Outer.Frame.workKeys_transport, Transport.liftInput_storageKeys]
  unfold SmallOrder.Preparation.tableFrame SmallOrder.Preparation.offsetRead
    OffsetPoint.Runtime.Preparation.tableFrame OffsetPoint.Runtime.Preparation.offsetRead
    WindowTables.Outer.Preparation.Signed.retainedFrame
  exact WindowTables.Outer.Frame.retained_workKeys_avoid_original
    (OffsetPoint.Runtime.resultCtx (SmallOrder.Prefix.post base scalarWidth) width) width
    (2 * (baseCount + 1))
    (.storage (OffsetPoint.Runtime.resultRef (SmallOrder.Prefix.post base scalarWidth)
      width).toCStorageRef)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
noncomputable section

lemma original_factory_allocated_offset_free (base : RuntimeCtx .quantum)
    (width scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    {inner : RuntimeCtx .quantum} (window : Nat)
    (allocation : QuantumAllocationFrame
      (Factory.Prepared.context base width scalarWidth baseCount empty)
      (Factory.Prepared.context base width scalarWidth baseCount empty) inner
      (WindowTables.Outer.tableShapes width (2 ^ window)))
    (row : Fin (2 * (baseCount + 1))) :
    let frame := Factory.Prepared.tableFrame base width scalarWidth baseCount empty
    let table := frame.tableFrame allocation.transport allocation.cells allocation.distinct
      allocation.separated row
    ∀ key ∈ table.outputKeys,
      key ∉ (allocation.transport.liftInput
        (Factory.Prepared.offsetRead base width scalarWidth baseCount empty)).storageKeys := by
  intro frame table key written
  exact WindowTables.Outer.Frame.tableFrame_outputKeys_avoids_original frame allocation.transport
    allocation.cells allocation.distinct allocation.separated row
    (Factory.Prepared.offsetRead base width scalarWidth baseCount empty)
    (original_factory_work_avoids_offset base width scalarWidth baseCount empty) key written

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
