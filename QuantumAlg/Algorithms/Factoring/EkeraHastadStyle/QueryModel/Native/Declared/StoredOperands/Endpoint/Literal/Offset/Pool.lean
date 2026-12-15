/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Distance.Prefix.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Offset.Loading.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Signed.Resources

/-! # Exact signed-load multiplicities of the actual lattice scan -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan

open Execution ClassicalRoutines.ConstantWord

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]

def positiveSteps (value : Int) : Nat := if 0 ≤ value then value.natAbs else 0

def negativeSteps (value : Int) : Nat := if 0 ≤ value then 0 else value.natAbs

private def clearPool (width : Nat) : ResourcePool model :=
  ResourcePool.singleton
    (.classicalOperation (BitWord.selectedCoordinate (.wordBinary .bitXor width)))

private def incrementPool (width : Nat) : ResourcePool model :=
  ResourcePool.singleton
    (.classicalOperation (BitWord.selectedCoordinate (.wordUnary .increment width)))

private def decrementPool (width : Nat) : ResourcePool model :=
  ResourcePool.singleton
    (.classicalOperation (BitWord.selectedCoordinate (.wordUnary .decrement width)))

private lemma signedTrace_pool (width : Nat) (value : Int) :
    ResourcePool.ofList (Signed.nativeTrace (model := model) width value) =
      clearPool width + ResourcePool.scale (positiveSteps value) (incrementPool width) +
        ResourcePool.scale (negativeSteps value) (decrementPool width) := by
  by_cases h : 0 ≤ value <;>
    simp [Signed.nativeTrace, Signed.loopTrace, Signed.opcode, positiveSteps, negativeSteps, h,
      clearPool, incrementPool, decrementPool, ResourcePool.ofList_replicate]

def offsetSteps (steps : Int → Nat) (offset : NumberTheory.IntegerPoint3) : Nat :=
  steps offset.1 + steps offset.2.1 + steps offset.2.2

private lemma offsetTrace_pool (width : Nat) (offset : NumberTheory.IntegerPoint3) :
    ResourcePool.ofList (LatticeOffsetMaterializer.offsetTrace (model := model) width offset) =
      ResourcePool.scale 3 (clearPool width) +
        ResourcePool.scale (offsetSteps positiveSteps offset) (incrementPool width) +
        ResourcePool.scale (offsetSteps negativeSteps offset) (decrementPool width) := by
  simp only [LatticeOffsetMaterializer.offsetTrace, ResourcePool.ofList_append, signedTrace_pool,
    offsetSteps, ResourcePool.scale, add_nsmul]
  rw [show 3 • clearPool (model := model) width =
      clearPool width + clearPool width + clearPool width by
    rw [show (3 : Nat) = 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, one_nsmul]]
  ac_rfl

private def fixedSlotPool (width modulus : Nat) : ResourcePool model :=
  LatticeCandidateSlotMachine.runtimeEventEnvelope model width modulus (0, 0, 0)

/-- The actual offset changes only the signed unit-step multiplicities. -/
lemma runtimeEventEnvelope_offset (width modulus : Nat) (offset : NumberTheory.IntegerPoint3) :
    LatticeCandidateSlotMachine.runtimeEventEnvelope model width modulus offset =
      fixedSlotPool width modulus +
        ResourcePool.scale (offsetSteps positiveSteps offset) (incrementPool width) +
        ResourcePool.scale (offsetSteps negativeSteps offset) (decrementPool width) := by
  simp only [fixedSlotPool, LatticeCandidateSlotMachine.runtimeEventEnvelope,
    LatticeCandidateDistancePrefix.prefixTrace, ResourcePool.ofList_append, offsetTrace_pool]
  simp only [offsetSteps, positiveSteps, negativeSteps, Int.natAbs_zero, le_refl, ite_true,
    ResourcePool.scale_zero, add_zero]
  ac_rfl

/-- Count the two signed coordinates independently of the common physical slot. -/
lemma runtimeOffsetsEnvelope_eq_counts (width modulus : Nat)
    (offsets : List NumberTheory.IntegerPoint3) :
    runtimeOffsetsEnvelope model width modulus offsets =
      ResourcePool.scale offsets.length (fixedSlotPool width modulus) +
        ResourcePool.scale ((offsets.map (offsetSteps positiveSteps)).sum) (incrementPool width) +
        ResourcePool.scale ((offsets.map (offsetSteps negativeSteps)).sum)
          (decrementPool width) := by
  induction offsets with
  | nil => simp [runtimeOffsetsEnvelope, ResourcePool.scale_zero]
  | cons offset tail induction =>
      simp only [runtimeOffsetsEnvelope, runtimeEventEnvelope_offset, induction, List.length_cons,
        List.map_cons, List.sum_cons, ResourcePool.scale, add_nsmul, one_nsmul]
      ac_rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateScan
