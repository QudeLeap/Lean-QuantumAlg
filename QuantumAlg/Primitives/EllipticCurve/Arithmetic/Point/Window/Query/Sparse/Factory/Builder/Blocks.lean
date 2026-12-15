module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder

/-! # Complete density blocks of the same actual runtime table constructor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

def runtimeBuilderBlocks {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (table : TableFrame ctx width (2 ^ window)) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (Store ctx × (model.HiddenState ×
      (History × (table.runtimeCircuit (model := model)).Path))) →
      DensityOperator (ctx.register.prod Reference) :=
  fun returned => (((table.runtimeCircuit (model := model)).execute environment Reference
    state).block returned)

lemma runtimeBuilderBlocks_apply {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width window : Nat}
    (table : TableFrame ctx width (2 ^ window)) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (returned : Store ctx × (model.HiddenState ×
      (History × (table.runtimeCircuit (model := model)).Path))) :
    runtimeBuilderBlocks table environment Reference state returned =
      (((table.runtimeCircuit (model := model)).execute environment Reference state).block
        returned) := rfl

private lemma allocated_builder_input_domain {kind : ProblemKind}
    {outer inner : RuntimeCtx kind} {width scalarWidth rowCount length : Nat}
    (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (frame : Outer.Frame outer width rowCount) (lift : Transport outer inner)
    (cells : Cells inner (Outer.tableShapes width length)) (distinct : cells.Distinct)
    (separated : cells.TransportSeparated lift) (row : Fin rowCount)
    (offset : CInputRef outer (PointEquality.RawPointShape width)) (store : Store inner)
    (actual : divisionInputDomain witness point
      (store.read (lift.liftInput (divisionInputs frame offset row)))) :
    rawOffsetDomain witness (store.read (lift.liftInput offset)) ∧
      divisionOperandDomain witness.curve point
        (store.read (divisionBuilderOperands
          (frame.tableFrame lift cells distinct separated row))) := by
  rw [divisionBuilderOperands_allocated]
  exact actual

private lemma allocated_builder_supported_domain {kind : ProblemKind}
    {outer inner : RuntimeCtx kind} {width scalarWidth rowCount length : Nat}
    (witness : Input.Witness width scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (frame : Outer.Frame outer width rowCount) (lift : Transport outer inner)
    (cells : Cells inner (Outer.tableShapes width length)) (distinct : cells.Distinct)
    (separated : cells.TransportSeparated lift) (row : Fin rowCount)
    (offset : CInputRef outer (PointEquality.RawPointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference History)
    (actual : ∀ entry, 0 < (state.block entry).mass →
      divisionInputDomain witness point
        (entry.1.read (lift.liftInput (divisionInputs frame offset row)))) :
    ∀ entry, 0 < (state.block entry).mass →
      rawOffsetDomain witness (entry.1.read (lift.liftInput offset)) ∧
        divisionOperandDomain witness.curve point
          (entry.1.read (divisionBuilderOperands
            (frame.tableFrame lift cells distinct separated row))) := by
  intro entry live
  exact allocated_builder_input_domain witness point frame lift cells distinct separated row
    offset entry.1 (actual entry live)

private lemma builder_supported_post_domain {model : ExecutionModel} [BitWord.Selected model]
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
    ∀ returned, 0 < (runtimeBuilderBlocks table environment Reference state returned).mass →
      divisionPostDomain witness (signedRowPoint witness second index)
        (returned.1.read (divisionPostRead table offset)) := by
  intro returned positive
  exact (divisionPostDomain_read_iff witness (signedRowPoint witness second index) table offset
    returned.1).mpr (division_builder_supported_domain witness large bounded table offset second
      index free environment Reference state inputs returned positive)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
