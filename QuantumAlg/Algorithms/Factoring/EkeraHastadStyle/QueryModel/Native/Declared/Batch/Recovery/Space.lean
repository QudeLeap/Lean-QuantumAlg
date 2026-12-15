/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Space.Context
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Resources

/-! # Independent EH batch recovery workspace allowance -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery

open Execution

noncomputable section

/-- The independent recovery capacity includes every lexical package and native-power scratch. -/
def recoverySpace (N : Nat) : SpacePool .quantum :=
  LatticeBatchRecoveryWorkspace.allocationSpace N +
    ClassicalRoutines.Modular.NativePower.Runtime.Borrowed.scratch .quantum (modulusBits N)

/-- Source, reset and recovery scratch occur in sequence beside the same fixed result storage. -/
def scratchSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.max (Batch.scratchSpace N) (recoverySpace N)

/-- Every fixed result and the only bank remain live beside the largest temporary allowance. -/
def additionalSpace (N : Nat) : SpacePool .quantum := Batch.retainedSpace N + scratchSpace N

private lemma sampler_allowance (N : Nat) (caller : SpacePool .quantum) :
    Batch.additionalSpace N + caller ≤ additionalSpace N + caller :=
  add_le_add (add_le_add (le_refl _) (SpacePool.le_max_left _ _)) (le_refl _)

private lemma recovery_allowance (N : Nat) (caller : SpacePool .quantum) :
    recoverySpace N + (Batch.retainedSpace N + caller) ≤
      additionalSpace N + caller := by
  intro axis
  have bounded := SpacePool.le_max_right (Batch.scratchSpace N)
    (recoverySpace N) axis
  change _ ≤ scratchSpace N axis at bounded
  change recoverySpace N axis +
    (Batch.retainedSpace N axis + caller axis) ≤
      (Batch.retainedSpace N axis + scratchSpace N axis) + caller axis
  omega


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery
