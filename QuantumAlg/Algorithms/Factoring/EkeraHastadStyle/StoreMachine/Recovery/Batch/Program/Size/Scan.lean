/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification.Normalization
import all QuantumAlg.Components.Classical.FirstAccepted.Direct
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Distance.Prefix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Distance.Comparison
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Offset.Loading
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Exponent
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Selection
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Initialized
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Slot.Program
import all QuantumAlg.Components.Classical.Modular.NativePower.Size

/-! # Stored size of the original fixed-modulus candidate scan -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines ClassicalAlgorithms.Modular
open ClassicalRoutines.NumberTheory.SignedWord

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {coordinateWidth modulusWidth N m ell : Nat}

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

private lemma originalPower_size (spec : ModulusSpec modulusWidth)
    (refs : LatticeCandidatePowerMachine.Refs ctx modulusWidth coordinateWidth) :
    (LatticeCandidatePowerMachine.candidatePowerInto (model := model) spec refs).size =
      Modular.NativePower.fixedModulusCodeSize modulusWidth coordinateWidth + 2 := by
  simp only [LatticeCandidatePowerMachine.candidatePowerInto,
    LatticeCandidatePowerMachine.powerInto,
    Circuit.circuit_seq_size, Modular.NativePower.into_size, BitWord.instruction,
    Circuit.circuit_classical_size]
  omega

private def originalSlotSize (coordinateWidth modulusWidth : Nat) : Nat :=
  Modular.NativePower.fixedModulusCodeSize modulusWidth coordinateWidth + 119

private lemma originalSlot_size (spec : ModulusSpec modulusWidth)
    (offset : NumberTheory.IntegerPoint3)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth) :
    (LatticeCandidateSlotMachine.candidateSlotInto (model := model) spec offset refs).size =
      originalSlotSize coordinateWidth modulusWidth := by
  simp only [LatticeCandidateSlotMachine.candidateSlotInto,
    LatticeCandidateSlotMachine.rangeChecksInto, LatticeCandidateSlotMachine.exponentChecksInto,
    LatticeCandidateSlotMachine.powerSelectionInto, Circuit.circuit_seq_size, distance_size,
    range_size, exponent_size, originalPower_size, selector_size, originalSlotSize]
  omega

private lemma originalOffsets_size (spec : ModulusSpec modulusWidth)
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (offsets : List NumberTheory.IntegerPoint3) :
    (LatticeCandidateScan.scanOffsetsInto (model := model) spec refs offsets).size =
      1 + offsets.length * (originalSlotSize coordinateWidth modulusWidth + 1) := by
  induction offsets with
  | nil =>
    simp only [LatticeCandidateScan.scanOffsetsInto, Circuit.circuit_id_size, List.length_nil,
      Nat.zero_mul, Nat.add_zero]
  | cons offset rest previous =>
      rw [LatticeCandidateScan.scanOffsetsInto, Circuit.circuit_seq_size, originalSlot_size,
        previous, List.length_cons, Nat.add_mul]
      omega

/-- The allowance counts the initial clear, every actual fixed-modulus slot, and final identity. -/
def originalScanSize (coordinateWidth modulusWidth : Nat) : Nat :=
  3 + LatticeCandidateScan.offsets.toList.length *
    (originalSlotSize coordinateWidth modulusWidth + 1)

lemma originalScan_size (input : Input N)
    (refs : LatticeCandidateSlotMachine.Refs ctx
      (RSA.ShortLogWidths.coordinateWidth N m ell) (modulusBits N)) :
    (LatticeCandidateScanInitialized.initializedScanInto (model := model) (m := m) (ell := ell)
      input refs).size =
      originalScanSize (RSA.ShortLogWidths.coordinateWidth N m ell) (modulusBits N) := by
  have initial :
      (LatticeCandidateSelectorInit.clearAcceptedInto (model := model) refs.selector.selection
        ).size = 1 := rfl
  rw [LatticeCandidateScanInitialized.initializedScanInto, Circuit.circuit_seq_size, initial,
    LatticeCandidateScan.scanInto, originalOffsets_size]
  unfold originalScanSize
  omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
