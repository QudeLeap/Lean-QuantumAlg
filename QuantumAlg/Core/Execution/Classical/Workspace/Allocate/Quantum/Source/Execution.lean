module
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Pop

/-! # Actual lexical execution is the complete pop of its unique terminal execution -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
open ClassicalWorkspace
noncomputable section

lemma execute_eq_popTerminal {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [historyFinite : Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (fun returned =>
      (((withCellsWithQuantumWiresFrom transport same shapes body).execute environment
        Reference state).block returned).matrix) =
      popTerminalCircuitBlocks transport same Reference shapes body
        (fun returned =>
          (((terminalCircuit transport same shapes body).execute environment Reference
            (terminalStateFrom transport same Reference shapes state)).block returned).matrix) := by
  let actual := fun {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
    (distinct : cells.Distinct) (lift : Transport outer inner)
    (separated : cells.TransportSeparated lift)
    (innerSame : outer.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix ctx inner)
    (input : State inner Reference (model.HiddenState × History)) =>
      fun returned =>
        (((body cells distinct lift separated innerSame extension).execute environment
          Reference input).block returned).matrix
  have executed := blocksWithCellsFrom_actual transport same shapes body Reference actual
    environment (fun {_} _ _ => True)
    (by intro inner lift key shape fresh input allowed; trivial)
    (by intro inner cells distinct lift separated innerSame extension input allowed; rfl)
    state True.intro
  exact executed.trans
    (blocksWithCellsFrom_eq_popTerminal transport same shapes body Reference actual state)

end
end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
