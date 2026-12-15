/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Core.Execution.Input
import all QuantumAlg.Util.Classical.Modular.Basic

/-!
# Original source values in the two actual runtime inputs

Validity constrains only supported local stores. Both actual borrowed words
represent the original mathematical problem, while arbitrary external
reference correlations remain permitted. No execution certificate is supplied.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

/-- Both actual input cells represent the original modulus and canonical reduced base. -/
def HasSourceInputs {N x r t width : Nat} (hinput : OrderFinding.Input N x r)
    (access : ModExpOracleAccess N x t width)
    (state : ExecutionState (Store (pre width)) (pre width).register) : Prop :=
  ∀ store, 0 < (state.block store).mass →
    store.read (modulusSourceRef width) =
        .unsignedWord (modulusSpec hinput access).extendedWord ∧
      store.read (baseSourceRef width) = encodedBase hinput access

/-- Local supported-store validity transfers without constraining the external reference. -/
lemma sourceInputs_read_of_supported {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register} (input : Execution.Input (pre width) Reference)
    (valid : HasSourceInputs hinput access input.localState)
    (store : Store (pre width)) (supported : 0 < (input.state.block store).mass) :
    store.read (modulusSourceRef width) =
        .unsignedWord (modulusSpec hinput access).extendedWord ∧
      store.read (baseSourceRef width) = encodedBase hinput access := by
  apply valid store
  rw [Execution.Input.localState_block_mass]
  exact supported

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
