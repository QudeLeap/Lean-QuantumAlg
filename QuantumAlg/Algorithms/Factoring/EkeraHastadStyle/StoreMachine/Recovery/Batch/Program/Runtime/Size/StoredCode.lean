/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Body.Runtime

/-! # Static size of the full recovery program at any stored modulus width -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N sourceWidth additionalMembers : Nat}

/-- The syntax bound applies to the stored recovery code at every width. -/
lemma runtimeCode_size_le
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) :
    (runtimeCode (model := model) ctx modulus parameter terminals result).size ≤
      runtimeRecoverySizeLimit N additionalMembers := by
  unfold runtimeCode runtimeRecoverySizeLimit
  refine batchWorkspaces_size_le ctx N (runtimeRecoveryBodySizeLimit N additionalMembers)
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport)) ?_
  intro _ _ top _ topTransport _ cells pairTransport _
  exact runtimeRecoveryBody_size_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
