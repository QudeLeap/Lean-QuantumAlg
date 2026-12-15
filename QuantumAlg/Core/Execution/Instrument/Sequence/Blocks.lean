/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Core.Execution.State.Blocks
import all QuantumAlg.Core.Execution.Instrument.Execution

/-!
# Complete block data through actual sequential history reassociation

The raw matrix prediction retains every actual first and second path and the
original service state. Correctness uses the first state and second block law
only at this actual intermediate state.
-/

namespace QuantumAlg.Execution
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

namespace Instrument

/-- Reassociate the complete actual history through its full finite matrix fiber. -/
def sequenceBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
    (first second : Circuit model ctx ctx allowAllocation) (Reference : Register)
    {History : Type} [Fintype History]
    (blocks : (Store ctx × (model.HiddenState × ((History × first.Path) × second.Path))) →
      HilbertOperator (ctx.register.prod Reference)) :
    (Store ctx × (model.HiddenState × (History × (first.seq second).Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  mapClassicalBlocks (fun entry =>
    (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))) blocks

/-- Actual intermediate state and child blocks determine every original sequential block. -/
lemma sequenceBlocks_actual {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} (first second : Circuit model ctx ctx allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (middle : State ctx Reference (model.HiddenState × (History × first.Path)))
    (firstActual : first.execute environment Reference state = middle)
    (blocks : (Store ctx × (model.HiddenState × ((History × first.Path) × second.Path))) →
      HilbertOperator (ctx.register.prod Reference))
    (secondActual : (fun result =>
      ((second.execute environment Reference middle).block result).matrix) = blocks) :
    (fun result => (((first.seq second).execute environment Reference state).block result).matrix) =
      sequenceBlocks first second Reference blocks := by
  let finished := second.execute environment Reference middle
  let wrap : Store ctx × (model.HiddenState × ((History × first.Path) × second.Path)) →
      Store ctx × (model.HiddenState × (History × (first.seq second).Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))
  have actual : (first.seq second).execute environment Reference state =
      finished.mapClassical wrap := by
    rw [Circuit.execute_seq, firstActual]
    exact ExecutionState.executionState_mapClassical_congr finished rfl
  refine (congrArg (fun output : State ctx Reference
    (model.HiddenState × (History × (first.seq second).Path)) =>
      fun result => (output.block result).matrix) actual).trans ?_
  exact (mapClassicalBlocks_actual finished wrap).trans
    (congrArg (mapClassicalBlocks wrap) secondActual)

end Instrument
end
end QuantumAlg.Execution
