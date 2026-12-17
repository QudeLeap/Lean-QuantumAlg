/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Resources
import all QuantumAlg.Core.Execution.Classical.Retained.Bounds

/-! # Exact space of the actual shared RSA operand frame -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

/-- One extra classical bit is the carry position of the actual exponent word. -/
def operandSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.unsignedWord (4 * arithmeticBits N + 1))

/-- The four reused words add exactly 8193 classical bits in the original RSA-2048 instance. -/
lemma rsa2048_operandSpace (key : QuantumAlg.RSA.RSAKeyPairBits 1024) :
    operandSpace key.modulus .classicalBits = 8193 := by
  change 4 * arithmeticBits key.modulus + 1 = 8193
  rw [arithmeticBits_sameBit key (by decide)]

private lemma operandShapes_space (N : Nat) :
    ((operandShapes N).map (SpacePool.ofShape (kind := .quantum))).sum = operandSpace N := by
  ext axis
  change SpacePool.count axis _ = SpacePool.count axis _
  cases axis <;> simp only [operandShapes, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, SpacePool.count_add, SpacePool.count_zero,
    SpacePool.count_classicalBits_ofShape, SpacePool.count_quantumSystems_ofShape, CShape.bitWidth]
  omega

/-- All four actual retained cells contribute classical capacity to the resident count. -/
lemma operandContext_resident (base : RuntimeCtx .quantum) (N : Nat) :
    (operandContext base N).residentSpace = operandSpace N + base.residentSpace := by
  exact (RetainedCells.context_residentSpace base (operandShapes N)).trans
    (congrArg (fun space => space + base.residentSpace) (operandShapes_space N))

/-- Each measured arithmetic operand is charged as auxiliary retained capacity. -/
lemma operandContext_auxiliary (base : RuntimeCtx .quantum) (N : Nat) :
    (operandContext base N).auxiliarySpace = operandSpace N + base.auxiliarySpace := by
  exact (RetainedCells.context_auxiliarySpace base (operandShapes N)).trans
    (congrArg (fun space => space + base.auxiliarySpace) (operandShapes_space N))

section BatchFrame

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- The complete classical frame charges the four operand cells only once for all batches. -/
def runtimeFrameSpace (N count : Nat) : SpacePool .quantum :=
  Recycling.ClassicalFrame.frameSpace N count + operandSpace N

lemma callerContext_resident (base : RuntimeCtx .quantum) (N count : Nat) :
    (callerContext base N count).residentSpace =
      runtimeFrameSpace N count + base.residentSpace := by
  rw [Recycling.ClassicalFrame.rsaRecyclingFrame_context_resident, operandContext_resident,
    runtimeFrameSpace, add_assoc]

lemma callerContext_auxiliary (base : RuntimeCtx .quantum) (N count : Nat) :
    (callerContext base N count).auxiliarySpace =
      runtimeFrameSpace N count + base.auxiliarySpace := by
  rw [Recycling.ClassicalFrame.rsaRecyclingFrame_context_auxiliary, operandContext_auxiliary,
    runtimeFrameSpace, add_assoc]

/-- The actual allocation visits its full resident capacity at the original frame endpoint. -/
lemma allocation_resident (base : RuntimeCtx .quantum) (N count : Nat)
    (path : (allocate base N count).Path) :
    (allocate base N count).peakResidentSpace path =
      runtimeFrameSpace N count + base.residentSpace := by
  let operands := RetainedCells.allocate (model := Model) base (operandShapes N)
  let shared := Recycling.ClassicalFrame.allocate (operandContext base N) N count
  change (operands.seq shared).peakResidentSpace path = _
  rw [Circuit.peakResidentSpace_seq operands shared path]
  have fixed : shared.peakResidentSpace path.2 =
      Recycling.ClassicalFrame.frameSpace N count + (operandContext base N).residentSpace :=
    Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_resident
      (operandContext base N) N count path.2
  rw [fixed]
  refine (SpacePool.max_eq_right ?_).trans ?_
  · exact (RetainedCells.allocate_peakResidentSpace (model := Model) base
      (operandShapes N) path.1).trans
      (le_add_of_nonneg_left zero_le)
  · rw [operandContext_resident, runtimeFrameSpace, add_assoc]

/-- The same real retained cells determine the complete auxiliary allocation peak. -/
lemma allocation_auxiliary (base : RuntimeCtx .quantum) (N count : Nat)
    (path : (allocate base N count).Path) :
    (allocate base N count).peakAuxiliarySpace path =
      runtimeFrameSpace N count + base.auxiliarySpace := by
  let operands := RetainedCells.allocate (model := Model) base (operandShapes N)
  let shared := Recycling.ClassicalFrame.allocate (operandContext base N) N count
  change (operands.seq shared).peakAuxiliarySpace path = _
  rw [Circuit.peakAuxiliarySpace_seq operands shared path]
  have fixed : shared.peakAuxiliarySpace path.2 =
      Recycling.ClassicalFrame.frameSpace N count + (operandContext base N).auxiliarySpace :=
    Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_auxiliary
      (operandContext base N) N count path.2
  rw [fixed]
  refine (SpacePool.max_eq_right ?_).trans ?_
  · exact (RetainedCells.allocate_peakAuxiliarySpace (model := Model) base
      (operandShapes N) path.1).trans
      (le_add_of_nonneg_left zero_le)
  · rw [operandContext_auxiliary, runtimeFrameSpace, add_assoc]

/-- Retention has zero duration for every event duration assignment. -/
lemma allocation_depth (base : RuntimeCtx .quantum) (N count : Nat)
    (duration : Resource.Event Model → Nat) (path : (allocate base N count).Path) :
    (allocate base N count).depth duration path = 0 := by
  change (RetainedCells.allocate (model := Model) base (operandShapes N)).depth duration path.1 +
    (Recycling.ClassicalFrame.allocate (operandContext base N) N count).depth duration path.2 = 0
  rw [RetainedCells.allocate_depth, Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_depth]

end BatchFrame

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
