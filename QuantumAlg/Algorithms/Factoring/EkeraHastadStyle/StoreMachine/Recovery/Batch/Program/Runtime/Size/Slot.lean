/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Depth
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Size
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Complete stored syntax of one actual lattice-recovery candidate slot -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

noncomputable section

open Execution ClassicalRoutines ClassicalRoutines.NumberTheory.SignedWord

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {coordinateWidth modulusWidth : Nat}

private lemma offset_size (offset : NumberTheory.IntegerPoint3)
    (refs : LatticeOffsetMaterializer.Refs ctx coordinateWidth) :
    (LatticeOffsetMaterializer.setOffsetInto (model := model) offset refs).size = 14 := rfl

private lemma distance_size (offset : NumberTheory.IntegerPoint3)
    (refs : LatticeCandidateDistancePrefix.Refs ctx coordinateWidth) :
    (LatticeCandidateDistancePrefix.candidateDistancePrefixInto (model := model) offset
      refs).size = 66 := by
  have fixed :
      (LatticeCandidateDistancePrefix.candidateDistanceInto (model := model) refs).size = 51 := rfl
  rw [LatticeCandidateDistancePrefix.candidateDistancePrefixInto, Circuit.circuit_seq_size,
    offset_size, fixed]

private lemma range_size (refs : LatticeNearTargetScale.Refs ctx coordinateWidth) :
    (LatticeNearTargetScale.scaleInto (model := model) refs).size = 15 := rfl

private lemma exponent_size (refs : LatticeCandidateExponent.Refs ctx coordinateWidth) :
    (LatticeCandidateExponent.candidateExponentInto (model := model) refs).size = 21 := by
  cases coordinateWidth <;>
    simp only [LatticeCandidateExponent.candidateExponentInto,
      LatticeCandidateExponent.normalizeInto,
    normalizeMagnitude, selectMagnitude, magnitudeArm, classifySign,
    LatticeCandidateExponent.suffixInto, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    BitWord.instruction, Circuit.circuit_classical_size]

private lemma selector_size (refs : LatticeCandidateSelector.Refs ctx coordinateWidth) :
    (LatticeCandidateSelector.candidateSelectorInto (model := model) refs).size = 11 := by
  simp only [LatticeCandidateSelector.candidateSelectorInto, LatticeCandidateSelector.selectionInto,
    FirstAccepted.Direct.into, FirstAccepted.Direct.pendingArm, FirstAccepted.Direct.copyBody,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size]
  rfl

private lemma power_size
    (refs : LatticeCandidatePowerMachine.Refs ctx modulusWidth coordinateWidth) :
    (LatticeCandidatePowerMachine.runtimeInto (model := model) refs).size =
      Modular.NativePower.Runtime.Borrowed.codeSize coordinateWidth + 2 := by
  rw [LatticeCandidatePowerMachine.runtimeInto, Circuit.circuit_seq_size,
    Modular.NativePower.Runtime.Borrowed.into_size]
  simp only [BitWord.instruction, Circuit.circuit_classical_size]
  omega

/-- Each offset loop stores one body. Both sign and selection branches count in full. -/
def runtimeSlotSizeLimit (coordinateWidth : Nat) : Nat :=
  Modular.NativePower.Runtime.codeSize coordinateWidth + 119

/-- Each slot saves the local modulus, its copy instruction and the sequence node. -/
lemma runtimeSlot_size (offset : NumberTheory.IntegerPoint3)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    (LatticeCandidateSlotMachine.runtimeInto (model := model) offset refs).size + 3 =
      runtimeSlotSizeLimit coordinateWidth := by
  rw [LatticeCandidateSlotMachine.runtimeInto, LatticeCandidateSlotMachine.checkedRange,
    LatticeCandidateSlotMachine.checkedExponent, LatticeCandidateSlotMachine.checkedPower,
    Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    Circuit.circuit_seq_size, distance_size, range_size, exponent_size, power_size, selector_size]
  unfold runtimeSlotSizeLimit Modular.NativePower.Runtime.codeSize
    Modular.NativePower.Runtime.Borrowed.codeSize
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
