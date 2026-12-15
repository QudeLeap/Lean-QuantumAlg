module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.State
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Operands
import all
  QuantumAlg.Core.Execution.Classical.Workspace.Positive

/-! # Actual paid Factory state and supported input transport -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalWorkspace ClassicalWorkspace.AllocationSource
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

private lemma terminal_read_supported {kind : ProblemKind} {outer : RuntimeCtx kind}
    (Reference : Register) {History : Type} [Fintype History]
    {shape : CShape} (observed : CInputRef outer shape) (property : CShape.Value shape → Prop)
    (shapes : List CShape) (source : State outer Reference History)
    (supported : ∀ entry, 0 < (source.block entry).mass → property (entry.1.read observed)) :
    ∀ returned, 0 < ((AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
      shapes source).block returned).mass →
      property (returned.1.read ((AllocationSource.terminalFrameFrom (Transport.id outer) rfl
        shapes).2.transport.liftInput observed)) := by
  let Allowed : ∀ {inner : RuntimeCtx kind}, Transport outer inner →
      State inner Reference History → Prop := fun {_} lift current =>
    ∀ entry, 0 < (current.block entry).mass → property (entry.1.read (lift.liftInput observed))
  exact AllocationSource.terminalState_allowed (Transport.id outer) rfl Reference Allowed
    (by
      intro inner lift key nextShape fresh current currentAllowed entry positive
      rw [Transport.liftInput_underWorkspace]
      exact State.pushWorkspace_positive_read current key nextShape fresh (lift.liftInput observed)
        property currentAllowed entry positive)
    shapes source (by simpa only [Allowed, Transport.liftInput_id] using supported)

lemma factory_table_terminal_domain (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (highRemaining lowWidth : Nat) (second : Bool) (index : Fin (baseCount + 1)) :
    let allocation := Sequence.factoryTableAllocation base capacity scalarWidth baseCount empty
      highRemaining lowWidth
    let frame := Factory.Prepared.tableFrame base capacity scalarWidth baseCount empty
    ∀ returned, 0 < ((Sequence.factoryTableSourceState base capacity scalarWidth baseCount empty
      services input highRemaining lowWidth environment Reference state).block returned).mass →
      divisionInputDomain witness (signedRowPoint witness second index)
        (returned.1.read (allocation.2.transport.liftInput (divisionInputs frame
          (Factory.Prepared.offsetRead base capacity scalarWidth baseCount empty)
          (signedRowIndex second index)))) := by
  intro allocation frame
  exact terminal_read_supported Reference
    (divisionInputs frame (Factory.Prepared.offsetRead base capacity scalarWidth baseCount empty)
      (signedRowIndex second index))
    (divisionInputDomain witness (signedRowPoint witness second index))
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    ((Factory.Prepared.code base capacity scalarWidth baseCount empty services input).execute
      environment Reference state)
    (factory_division_input_domain base capacity scalarWidth baseCount empty services witness input
      environment Reference state validInput large second index)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
