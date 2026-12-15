module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution

/-! # Complete allocation execution at the original quantum control model -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
noncomputable section
namespace Query.Sparse.Sequence.FeedbackAllocation

lemma execute_eq_popTerminal (services : ClassicalOracleModel)
    {outer ctx : RuntimeCtx .quantum}
    (transport : Transport outer ctx) (retained : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit (Call.Control.model services) inner inner)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun returned =>
      (((withCellsWithQuantumWiresFrom (model := Call.Control.model services) transport retained
        shapes body).execute environment Reference state).block returned).matrix) =
      AllocationSource.popTerminalCircuitBlocks (model := Call.Control.model services)
        transport retained Reference shapes body
        (fun returned =>
          (((AllocationSource.terminalCircuit (model := Call.Control.model services)
            transport retained shapes body).execute environment Reference
              (AllocationSource.terminalStateFrom transport retained Reference shapes
                state)).block returned).matrix) := by
  exact AllocationSource.execute_eq_popTerminal (model := Call.Control.model services)
    transport retained shapes body environment Reference state

end Query.Sparse.Sequence.FeedbackAllocation
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
