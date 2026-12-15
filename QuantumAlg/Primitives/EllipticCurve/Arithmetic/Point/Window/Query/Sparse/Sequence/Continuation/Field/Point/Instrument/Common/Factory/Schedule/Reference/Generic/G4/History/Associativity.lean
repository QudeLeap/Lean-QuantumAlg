/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Complete returned history in sequential execution -/

namespace QuantumAlg.Execution.State

noncomputable section

/-- Group the two returned paths together without changing any complete record field. -/
private def associateSequenceHistory {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Hidden History First Second : Type}
    [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Second]
    (state : State ctx Reference (Hidden × ((History × First) × Second))) :
    State ctx Reference (Hidden × (History × (First × Second))) :=
  state.mapHistory (fun entry => (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2))))

end

end QuantumAlg.Execution.State

namespace QuantumAlg.Circuit

open Execution

noncomputable section

/-- Sequential interpretation uses this exact complete path grouping. -/
private lemma execute_seq_associateSequenceHistory {model : ExecutionModel}
    {pre middle post : RuntimeCtx model.kind} {allowAllocation : Bool}
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State pre Reference (model.HiddenState × History)) :
    (first.seq second).execute environment Reference state =
      State.associateSequenceHistory
        (second.execute environment Reference (first.execute environment Reference state)) :=
  Circuit.execute_seq environment first second state

end

end QuantumAlg.Circuit
