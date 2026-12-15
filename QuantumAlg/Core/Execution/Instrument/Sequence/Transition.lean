/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Core.Execution.State.Blocks
import all QuantumAlg.Core.Execution.Instrument.Execution

/-!
# Complete sequential matrix blocks across actual context changes

The first body may prepare a new context and the second may change it again.
Every original Store, service state, incoming history and actual body path is
retained in the complete finite matrix fiber. The intermediate state is the
actual first execution, with no normalized-mass assumption.
-/

namespace QuantumAlg.Execution
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
namespace Instrument

def sequenceTransitionBlocks {model : ExecutionModel}
    {pre middle post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation) (Reference : Register)
    {History : Type} [Fintype History]
    (blocks : (Store post × (model.HiddenState × ((History × first.Path) × second.Path))) →
      HilbertOperator (post.register.prod Reference)) :
    (Store post × (model.HiddenState × (History × (first.seq second).Path))) →
      HilbertOperator (post.register.prod Reference) :=
  mapClassicalBlocks (fun entry =>
    (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))) blocks

lemma sequenceTransitionBlocks_actual {model : ExecutionModel}
    {pre middle post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History))
    (middleState : State middle Reference (model.HiddenState × (History × first.Path)))
    (firstActual : first.execute environment Reference state = middleState)
    (blocks : (Store post × (model.HiddenState × ((History × first.Path) × second.Path))) →
      HilbertOperator (post.register.prod Reference))
    (secondActual : (fun result =>
      ((second.execute environment Reference middleState).block result).matrix) = blocks) :
    (fun result => (((first.seq second).execute environment Reference state).block result).matrix) =
      sequenceTransitionBlocks first second Reference blocks := by
  let finished := second.execute environment Reference middleState
  let wrap : Store post × (model.HiddenState × ((History × first.Path) × second.Path)) →
      Store post × (model.HiddenState × (History × (first.seq second).Path)) :=
    fun entry => (entry.1, (entry.2.1, (entry.2.2.1.1, (entry.2.2.1.2, entry.2.2.2))))
  have actual : (first.seq second).execute environment Reference state =
      finished.mapClassical wrap := by
    rw [Circuit.execute_seq, firstActual]
    exact ExecutionState.executionState_mapClassical_congr finished rfl
  refine (congrArg (fun output : State post Reference
    (model.HiddenState × (History × (first.seq second).Path)) =>
      fun result => (output.block result).matrix) actual).trans ?_
  exact (mapClassicalBlocks_actual finished wrap).trans
    (congrArg (mapClassicalBlocks wrap) secondActual)

end Instrument
end
end QuantumAlg.Execution
