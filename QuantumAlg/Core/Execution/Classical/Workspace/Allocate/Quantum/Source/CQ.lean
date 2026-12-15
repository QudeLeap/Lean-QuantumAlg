module
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution
import all QuantumAlg.Core.Execution.Instrument.Transport

/-! # Independent terminal CQ under complete dynamic lexical pop and actual code transport -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
open ClassicalWorkspace
noncomputable section

lemma execute_eq_transport_pop_of_terminalCQ
    {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (lift : Transport outer inner) → cells.TransportSeparated lift →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit model inner inner)
    (scopeCode : Circuit model ctx ctx)
    (sameScope : scopeCode = withCellsWithQuantumWiresFrom transport same shapes body)
    (terminalCode : Circuit model (terminalFrameFrom transport same shapes).1
      (terminalFrameFrom transport same shapes).1)
    (sameTerminal : terminalCode = terminalCircuit transport same shapes body)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (predicted : CircuitBlocks terminalCode Reference History)
    (terminalCQ :
      (fun returned =>
        (((terminalCode.execute environment Reference
          (terminalStateFrom transport same Reference shapes state)).block returned).matrix)) =
        predicted) :
    (fun returned =>
      (((scopeCode.execute environment Reference state).block returned).matrix)) =
      Instrument.CQ.transportCodeBlocks sameScope.symm Reference
        (popTerminalCircuitBlocks (History := History) transport same Reference shapes body
          (Instrument.CQ.transportCodeBlocks sameTerminal Reference predicted)) := by
  have terminal := Instrument.CQ.execute_blocks_transport_code sameTerminal environment Reference
    (terminalStateFrom transport same Reference shapes state) predicted terminalCQ
  have actual := execute_eq_popTerminal transport same shapes body environment Reference state
  have popped := congrArg
    (popTerminalCircuitBlocks (History := History) transport same Reference shapes body) terminal
  have combined := actual.trans popped
  have transported := Instrument.CQ.execute_blocks_transport_code sameScope.symm environment
    Reference state _ combined
  exact transported

end
end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
