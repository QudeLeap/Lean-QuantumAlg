/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv

/-! # State transport along equality of execution path types -/

namespace QuantumAlg.Execution.State

/-- A path type transport preserves the full physical state and all preceding records. -/
private lemma mapHistory_path_cast_heq {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Hidden History SourcePath TargetPath : Type}
    [Fintype Hidden] [Fintype History]
    [sourcePaths : Fintype SourcePath] [targetPaths : Fintype TargetPath]
    (same : SourcePath = TargetPath)
    (state : State ctx Reference (Hidden × (History × SourcePath))) :
    HEq (state.mapHistory (fun record : Hidden × (History × SourcePath) =>
      (record.1, (record.2.1, cast same record.2.2))) :
      State ctx Reference (Hidden × (History × TargetPath))) state := by
  cases same
  have samePaths : targetPaths = sourcePaths := Subsingleton.elim _ _
  cases samePaths
  have sameHistory : (fun record : Hidden × (History × SourcePath) =>
      (record.1, (record.2.1, cast (rfl : SourcePath = SourcePath) record.2.2))) =
        _root_.id := by
    funext record
    rcases record with ⟨hidden, history, path⟩
    rfl
  rw [sameHistory]
  exact heq_of_eq (Circuit.OperationalEquiv.mapHistory_id state)

end QuantumAlg.Execution.State
