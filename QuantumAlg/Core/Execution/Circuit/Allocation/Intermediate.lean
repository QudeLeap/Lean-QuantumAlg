/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Allocation

/-! # Context preservation at every boundary of an endomorphic sequence -/

namespace QuantumAlg.Circuit

open Execution

private lemma sameContext_or_more_keys {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool} (code : Circuit model pre post allowAllocation) :
    pre = post ∨ pre.keys.length < post.keys.length := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ | iterate
  | embed | quantumLayoutView | parallelClassical | parallelQuantum | workspace =>
      exact .inl rfl
  | retain | prepareZero => exact .inr (Nat.lt_succ_self _)
  | seq first second firstIH secondIH =>
      rcases firstIH with rfl | lt
      · exact secondIH
      rcases secondIH with rfl | gt
      · exact .inr lt
      exact .inr (lt.trans gt)
  | ifBit _ _ _ firstIH _ | ifOutcome _ _ _ _ firstIH _ => exact firstIH

private lemma sameContext_of_seq {model : ExecutionModel} {pre mid : RuntimeCtx model.kind}
    {allowAllocation : Bool} (first : Circuit model pre mid allowAllocation)
    (second : Circuit model mid pre allowAllocation) :
    pre = mid := by
  rcases sameContext_or_more_keys first with eq | lt
  · exact eq
  rcases sameContext_or_more_keys second with eq | gt
  · exact eq.symm
  exact absurd (lt.trans gt) (lt_irrefl _)

end QuantumAlg.Circuit
