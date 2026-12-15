/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Space
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Space
import all QuantumAlg.Core.Base.Accounting.Context

/-! # The actual stored-input algorithm and its source admission -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint

noncomputable section

open Execution

/-- The actual source sampler and retained decoder depend only on their register geometry. -/
@[reducible] public def algorithm (t width : Nat) := Runtime.algorithm t width

private lemma input_resident (width : Nat) :
    (Runtime.inputContext width).residentSpace =
      SpacePool.ofShape (.unsignedWord (width + 1)) +
        SpacePool.ofShape (.canonicalResidue width) := by
  change ((ShorSourceJoint.SourceRuntimeEndpoint.baseContext width).addBorrowedInput
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusKey width) (.unsignedWord (width + 1))
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusFresh width)).residentSpace = _
  rw [RuntimeCtx.residentSpace_addBorrowedInput]
  have initial : (ShorSourceJoint.SourceRuntimeEndpoint.baseContext width).residentSpace =
      SpacePool.ofShape (.canonicalResidue width) := by
    unfold ShorSourceJoint.SourceRuntimeEndpoint.baseContext ShorSourceJoint.pre
    rw [RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty, add_zero]
  rw [initial]

private lemma input_auxiliary (width : Nat) :
    (Runtime.inputContext width).auxiliarySpace = 0 := by
  change ((ShorSourceJoint.SourceRuntimeEndpoint.baseContext width).addBorrowedInput
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusKey width) (.unsignedWord (width + 1))
    (ShorSourceJoint.SourceRuntimeEndpoint.modulusFresh width)).auxiliarySpace = 0
  rw [RuntimeCtx.auxiliarySpace_addBorrowedInput]
  unfold ShorSourceJoint.SourceRuntimeEndpoint.baseContext ShorSourceJoint.pre
  rw [RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty]

private lemma residentAllowance_literal (t width : Nat) :
    Runtime.residentAllowance t width =
    SpacePool.ofCounts
      [(.quantumSystems 2, t + width), (.classicalBits, 3 * t + 2 * width + 1)] := by
  change Sampling.Native.spaceBudget t width + (Runtime.inputContext width).residentSpace +
    SpacePool.ofShape (.unsignedWord t) = _
  rw [input_resident]
  funext axis
  change SpacePool.count axis (Sampling.Native.spaceBudget t width +
    (SpacePool.ofShape (.unsignedWord (width + 1)) + SpacePool.ofShape (.canonicalResidue width)) +
      SpacePool.ofShape (.unsignedWord t)) =
    SpacePool.count axis (SpacePool.ofCounts
      [(.quantumSystems 2, t + width), (.classicalBits, 3 * t + 2 * width + 1)])
  cases axis <;>
    simp [SpacePool.count, SpacePool.ofCounts, Sampling.Native.spaceBudget, SpacePool.ofShape]
  omega

private lemma auxiliaryAllowance_literal (t width : Nat) :
    Runtime.auxiliaryAllowance t width =
    SpacePool.ofCounts [(.quantumSystems 2, t + width), (.classicalBits, 3 * t)] := by
  change Sampling.Native.spaceBudget t width + (Runtime.inputContext width).auxiliarySpace +
    SpacePool.ofShape (.unsignedWord t) = _
  rw [input_auxiliary, add_zero]
  funext axis
  change SpacePool.count axis
    (Sampling.Native.spaceBudget t width + SpacePool.ofShape (.unsignedWord t)) =
      SpacePool.count axis (SpacePool.ofCounts
        [(.quantumSystems 2, t + width), (.classicalBits, 3 * t)])
  cases axis <;>
    simp [SpacePool.count, SpacePool.ofCounts, Sampling.Native.spaceBudget, SpacePool.ofShape]
  omega

/-- Canonical interpretation binds both actual words and retains the exact phase-grid domain. -/
public lemma problem_valid_source {N x t width : Nat}
    (access : ModExpOracleAccess N x t width) (order : Nat)
    (state : ExecutionState (Store (Runtime.inputContext width))
      (Runtime.inputContext width).register) :
    (Runtime.problem N x t width).valid (Sampling.Native.environment access) ⟨order, access⟩ state ↔
      ∃ source : OrderFinding.Input N x order,
        Runtime.SourceInputs source access state ∧ 0 < t ∧ order ∣ 2 ^ t := by
  constructor
  · rintro ⟨source, input, _, positive, dyadic⟩
    exact ⟨source, input, positive, dyadic⟩
  · rintro ⟨source, input, positive, dyadic⟩
    exact ⟨source, input, rfl, positive, dyadic⟩

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint
