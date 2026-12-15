module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program

/-! # Actual paid Factory state and supported input transport -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace ClassicalWorkspace.AllocationSource
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence

variable (base : RuntimeCtx .quantum) (capacity scalarWidth baseCount : Nat)
    (empty : base.quantumWires = [])

def factoryTableAllocation (highRemaining lowWidth : Nat) :=
  terminalFrameFrom
    (Transport.id (Factory.Prepared.context base capacity scalarWidth baseCount empty)) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))

def factoryTableFactor (highRemaining lowWidth : Nat) (row : Fin (2 * (baseCount + 1))) :=
  let allocation := factoryTableAllocation base capacity scalarWidth baseCount empty
    highRemaining lowWidth
  bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    (Factory.Prepared.tableFrame base capacity scalarWidth baseCount empty) row allocation.2

def factoryFeedbackAllocation (highRemaining lowWidth : Nat) :=
  terminalFrameFrom
    (Transport.id (factoryTableAllocation base capacity scalarWidth baseCount empty
      highRemaining lowWidth).1) rfl
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))

def factoryTableSourceState (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (highRemaining lowWidth : Nat)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :=
  terminalStateFrom
    (Transport.id (Factory.Prepared.context base capacity scalarWidth baseCount empty))
    rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    ((Factory.Prepared.code base capacity scalarWidth baseCount empty services input).execute
      environment Reference state)

def factoryBuiltTableState (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (highRemaining lowWidth : Nat) (row : Fin (2 * (baseCount + 1)))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :=
  let table := factoryTableFactor base capacity scalarWidth baseCount empty highRemaining lowWidth
    row
  (table.runtimeCircuit (model := Call.Control.model services)).execute environment Reference
    (factoryTableSourceState base capacity scalarWidth baseCount empty services input
      highRemaining lowWidth environment Reference state)

def factoryFeedbackSourceState (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (highRemaining lowWidth : Nat) (row : Fin (2 * (baseCount + 1)))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History)) :=
  terminalStateFrom
    (Transport.id (factoryTableAllocation base capacity scalarWidth baseCount empty
      highRemaining lowWidth).1) rfl Reference
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
    (factoryBuiltTableState base capacity scalarWidth baseCount empty services input
      highRemaining lowWidth row environment Reference state)

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Sequence

lemma factory_table_allocation_eq_terminal (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (highRemaining lowWidth : Nat) :
    factoryTableAllocation base capacity scalarWidth baseCount empty highRemaining lowWidth =
      terminalTableFrame (Factory.Prepared.context base capacity scalarWidth baseCount empty)
        capacity highRemaining lowWidth := rfl

lemma factory_feedback_allocation_eq_terminal (base : RuntimeCtx .quantum)
    (capacity scalarWidth baseCount : Nat) (empty : base.quantumWires = [])
    (highRemaining lowWidth : Nat) :
    factoryFeedbackAllocation base capacity scalarWidth baseCount empty highRemaining lowWidth =
      terminalFeedbackFrame
        (factoryTableAllocation base capacity scalarWidth baseCount empty highRemaining lowWidth).1
        capacity lowWidth := rfl

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
