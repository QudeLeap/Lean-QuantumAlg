/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Accounting

/-!
# The complete offset scan against the actual stored modulus

The original offsets, exponent normalization, checks and selector keep their
native allowances. Each candidate uses the real borrowed-modulus native power
and the same test against the computed target.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical

open Execution
open ClassicalRoutines.Modular.NativePower

noncomputable section

namespace LatticeCandidatePowerMachine

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- The actual borrowed modulus is loaded through the fixed bounded power loop. -/
def runtimeEventEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width exponentWidth : Nat) : ResourcePool model :=
  Runtime.eventEnvelope model width exponentWidth +
    ResourcePool.singleton (.classicalOperation
      (BitWord.selectedCoordinate (execution := model) (.wordBinary .equal width)))

lemma runtimeInto_pool_le (refs : Refs ctx width exponentWidth)
    (path : (runtimeInto (model := model) refs).Path) :
    (runtimeInto (model := model) refs).resourcePool path ≤
      runtimeEventEnvelope model width exponentWidth := by
  let power := Runtime.Borrowed.into (model := model) refs.modulus refs.generator
    refs.exponent refs.power
  let test := BitWord.instruction (execution := model) (equalityOp refs)
  have tested : test.resourcePool path.2 = ResourcePool.singleton (.classicalOperation
      (BitWord.selectedCoordinate (execution := model) (.wordBinary .equal width))) := by
    change ResourcePool.ofList (test.eventTrace path.2) = _
    rw [BitWord.bitWord_instruction_eventTrace]
    rfl
  change ResourcePool.ofList (power.eventTrace path.1 ++ test.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  change power.resourcePool path.1 + test.resourcePool path.2 ≤ _
  rw [tested]
  exact add_le_add
    (Runtime.Borrowed.into_pool_le refs.modulus refs.generator refs.exponent refs.power path.1)
    le_rfl

end LatticeCandidatePowerMachine

namespace LatticeCandidateSlotMachine

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

/-- Only the native power allowance changes inside the same five physical stages. -/
def runtimeEventEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (coordinateWidth modulusWidth : Nat) (offset : NumberTheory.IntegerPoint3) :
    ResourcePool model :=
  ResourcePool.ofList (LatticeCandidateDistancePrefix.prefixTrace coordinateWidth offset) +
    (ResourcePool.ofList (LatticeNearTargetScale.scaleTrace coordinateWidth) +
      (exponentEnvelope model coordinateWidth +
        (LatticeCandidatePowerMachine.runtimeEventEnvelope model modulusWidth coordinateWidth +
          LatticeCandidateSelector.candidateSelectorEventEnvelope model coordinateWidth)))

lemma runtimeInto_pool_le (refs : Refs ctx coordinateWidth modulusWidth)
    (offset : NumberTheory.IntegerPoint3) (path : (runtimeInto (model := model) offset refs).Path) :
    (runtimeInto (model := model) offset refs).resourcePool path ≤
      runtimeEventEnvelope model coordinateWidth modulusWidth offset := by
  change ResourcePool.ofList (_ ++ (_ ++ (_ ++ (_ ++ _)))) ≤ _
  simp only [ResourcePool.ofList_append]
  exact add_le_add
    (LatticeCandidateDistancePrefix.candidateDistancePrefixInto_resourcePool
      offset refs.distance path.1).le
    (add_le_add (LatticeNearTargetScale.scaleInto_resourcePool refs.nearTarget path.2.1).le
      (add_le_add (exponent_pool_le refs path.2.2.1)
        (add_le_add (LatticeCandidatePowerMachine.runtimeInto_pool_le refs.power path.2.2.2.1)
          (LatticeCandidateSelector.candidateSelectorInto_pool_le refs.selector path.2.2.2.2))))

end LatticeCandidateSlotMachine

namespace LatticeCandidateScan

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

/-- Complete chronological scan retains the original fixed offset list. -/
def runtimeOffsetsEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (coordinateWidth modulusWidth : Nat) : List NumberTheory.IntegerPoint3 → ResourcePool model
  | [] => 0
  | offset :: tail =>
    LatticeCandidateSlotMachine.runtimeEventEnvelope model coordinateWidth modulusWidth offset +
      runtimeOffsetsEnvelope model coordinateWidth modulusWidth tail

private lemma runtimeOffsets_pool_le
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (items : List NumberTheory.IntegerPoint3)
    (path : (runtimeOffsets (model := model) refs items).Path) :
    (runtimeOffsets (model := model) refs items).resourcePool path ≤
      runtimeOffsetsEnvelope model coordinateWidth modulusWidth items := by
  induction items with
  | nil => exact le_rfl
  | cons offset tail rest =>
    change ResourcePool.ofList (_ ++ _) ≤ _
    rw [ResourcePool.ofList_append]
    exact add_le_add (LatticeCandidateSlotMachine.runtimeInto_pool_le refs offset path.1)
      (rest path.2)

/-- Every actual offset occupies one slot of the width-only paid pool. -/
lemma runtimeInto_pool_le
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (path : (runtimeInto (model := model) refs).Path) :
    (runtimeInto (model := model) refs).resourcePool path ≤
      runtimeOffsetsEnvelope model coordinateWidth modulusWidth offsets.toList :=
  runtimeOffsets_pool_le refs offsets.toList path

end LatticeCandidateScan

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical
