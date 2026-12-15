module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all
  QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Tables

/-! # Real runtime Builder support with its actual table DATA and full operand reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.Modular.NativePower ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

def divisionBuilderOperands {kind : ProblemKind} {ctx : RuntimeCtx kind} {width length : Nat}
    (table : TableFrame ctx width length) : CInputRef ctx (divisionOperandShape width) :=
  .product (wordRead table.modulus)
    (.product table.zero (.product table.one
      (.product table.curveA (.product table.baseX table.baseY))))

lemma divisionBuilderOperands_allocated {kind : ProblemKind} {outer inner : RuntimeCtx kind}
    {width rowCount length : Nat} (frame : Outer.Frame outer width rowCount)
    (lift : Transport outer inner) (cells : Cells inner (Outer.tableShapes width length))
    (distinct : cells.Distinct) (separated : cells.TransportSeparated lift) (row : Fin rowCount) :
    divisionBuilderOperands (frame.tableFrame lift cells distinct separated row) =
      lift.liftInput (divisionOperands frame row) := rfl

lemma runtime_builder_supported_read_and_tableValue
    {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (curve : CurveSpec width) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (original : addOrderOf point = order) (fits : 2 ^ window < order)
    (table : TableFrame ctx width (2 ^ window))
    {shape : CShape} (observed : CInputRef ctx shape) (property : CShape.Value shape → Prop)
    (free : ∀ key ∈ table.outputKeys, key ∉ observed.storageKeys)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (inputs : ∀ entry, 0 < (state.block entry).mass →
      property (entry.1.read observed) ∧
        divisionOperandDomain curve point (entry.1.read (divisionBuilderOperands table))) :
    ∀ returned, 0 < (((table.runtimeCircuit (model := model)).execute environment Reference
      state).block returned).mass → property (returned.1.read observed) ∧
        TableFrame.TableValue curve table point returned.1 := by
  intro returned positive
  obtain ⟨source, live, same⟩ := table.runtimeCircuit_supported_read (model := model)
    curve.field environment Reference state observed free returned positive
  refine ⟨?_, ?_⟩
  · rw [same]
    exact (inputs source live).1
  · apply table.runtimeCircuit_supported_tableValue (model := model) curve environment Reference
      state point order prime large original fits ?_ returned positive
    intro entry supported
    exact (inputs entry supported).2

lemma division_builder_supported_domain {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width scalarWidth baseCount window : Nat}
    (witness : Input.Witness width scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (bounded : window ≤ 16) (table : TableFrame ctx width (2 ^ window))
    (offset : CInputRef ctx (PointEquality.RawPointShape width))
    (second : Bool) (index : Fin (baseCount + 1))
    (free : ∀ key ∈ table.outputKeys, key ∉ offset.storageKeys)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (inputs : ∀ entry, 0 < (state.block entry).mass →
      rawOffsetDomain witness (entry.1.read offset) ∧
        divisionOperandDomain witness.curve (signedRowPoint witness second index)
          (entry.1.read (divisionBuilderOperands table))) :
    ∀ returned, 0 < (((table.runtimeCircuit (model := model)).execute environment Reference
      state).block returned).mass →
      rawOffsetDomain witness (returned.1.read offset) ∧
        TableFrame.TableValue witness.curve table (signedRowPoint witness second index)
          returned.1 := by
  exact runtime_builder_supported_read_and_tableValue witness.curve
    (signedRowPoint witness second index) witness.instanceData.subgroupOrder
    witness.instanceData.subgroupOrder_prime (original_order_large witness large)
    (signedRowPoint_order witness second index large)
    (original_window_order_bound witness large window bounded) table offset
    (rawOffsetDomain witness) free environment Reference state inputs

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
