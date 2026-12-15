/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # Identity placement in a whole-state comparison -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

/-- Identity placement of a strict child keeps its actual path and completely unchanged output. -/
lemma SameOutcomes.embedRightStore {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allocate : Bool} (environment : model.Environment)
    {first : Circuit model ctx ctx allocate} {strict : Circuit model ctx ctx false}
    (same : SameOutcomes environment (left := first) (right := strict) (fun _ => ()) (fun _ =>
      ())) :
    SameOutcomes environment (left := first)
      (right := Circuit.embed (allowAllocation := true) (ContextEmbedding.identity ctx) strict)
      (fun _ => ()) (fun _ => ()) := by
  intro Reference History _ state
  have placed := execute_identity_embed (allowAllocation := true) strict environment Reference state
  exact (same Reference state).trans
    (congrArg (fun output => output.mapHistory (fun entry => (entry.1, (entry.2.1, ()))))
      placed).symm

end

end QuantumAlg.Circuit
