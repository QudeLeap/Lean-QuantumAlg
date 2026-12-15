/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.Bounds
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Encoder.Polynomial
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Compute.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Alignment.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Copy.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Length.Difference.Resources
import all QuantumAlg.Components.GateModel.Algorithm.Resources

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Boundary
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord.Polynomial

/-! # Independent polynomial resources of the complete actual controlled EEA boundary -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthAlignment

noncomputable section
open EncodedBit LengthCoordinates

def alignmentBound (width : Nat) : Nat := 3 * (width + 3) * width + 3 * (width + 3)

lemma actual_alignment_card (width : Nat) (field : Field) (first : Bool) :
    (program width field first).eventCost.card ≤ alignmentBound width := by
  have identity : (program width field first).eventCost.card =
      (program width field first).evaluatedEventDepth Resource.Event.quantumDuration := by
    rw [program, GateSpec.programList_eventCost_card, GateSpec.programList_quantumTime]
  have actual := (program_resources width field first).2.2
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have extra : publicBudget width field ≤ 3 * (width + 3) := by
    cases field <;> simp [publicBudget]
  have barrel := Nat.mul_le_mul_left (3 * (width + 3)) size
  rw [identity]
  unfold alignmentBound
  exact actual.trans (by omega)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthAlignment

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthBoundary

noncomputable section
open EncodedBit LengthCoordinates NumberTheory.SharedEEA

lemma boundary_card (width : Nat) (field : Field) :
    (prepareProgram width field).eventCost.card ≤ 8 * ScanMetadata.addressWidth width := by
  have constant : (constantProgram width field).eventCost.card ≤
      ScanMetadata.addressWidth width := by
    rw [constantProgram, Word.xorConstantProgram, GateSpec.programList_eventCost_card,
      Word.xorConstantGates_length]
    exact Word.constantOneIndices_length_le _
  have subtraction : (placement width field).subtractProgram.eventCost.card ≤
      7 * ScanMetadata.addressWidth width := by
    rw [Addition.TTK.WordPlacement.subtractProgram_eventCost, Addition.TTK.ttkLowRipple_event_count]
    omega
  rw [prepareProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add]
  exact (Nat.add_le_add constant subtraction).trans_eq (by omega)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthBoundary

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthClip

noncomputable section
open EncodedBit LengthCoordinates NumberTheory.SharedEEA

private lemma activation_card (width : Nat) : (activationProgram width).eventCost.card ≤ 3 := by
  rw [activationProgram, GateSpec.programList_eventCost_card]
  unfold activationGates
  split_ifs
  · exact le_refl 3
  · exact Nat.zero_le _

private lemma difference_card (width length : Nat)
    (fits : length ≤ ScanMetadata.addressWidth width) :
    (LengthDifference.program width length fits).eventCost.card ≤
      7 * ScanMetadata.addressWidth width + 2 := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card,
    LengthDifference.program_toffoli_count, LengthDifference.program_cnot_count,
    LengthDifference.program_singleQubit_count]
  split_ifs <;> omega

def clipBound (width : Nat) : Nat := 15 * (width + 1) + 5

lemma actual_clip_card (width : Nat) (field : Field) :
    (prepareProgram width field).eventCost.card ≤ clipBound width := by
  have boundary := LengthBoundary.boundary_card width field
  have activation := activation_card width
  have subtraction := difference_card width (subtractionWidth width) (subtractionWidth_fits width)
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have address : ScanMetadata.addressWidth width ≤ width + 1 := by
    change width.size + 1 ≤ width + 1; omega
  rw [prepareProgram, UnitaryCircuit.seq_eventCost, UnitaryCircuit.seq_eventCost,
    Multiset.card_add, Multiset.card_add]
  unfold clipBound
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthClip

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthPrepare

noncomputable section
open EncodedBit LengthCoordinates NumberTheory.SharedEEA

def preparationBound (width : Nat) : Nat :=
  LengthAlignment.alignmentBound width + LengthEncoder.encoderBound width +
    LengthClip.clipBound width

lemma actual_prepare_card (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width field first capacity).eventCost.card ≤ preparationBound width := by
  have alignment := LengthAlignment.actual_alignment_card width field first
  have encoder := LengthEncoder.actual_encoder_card width field first capacity
  have clipping := LengthClip.actual_clip_card width field
  rw [program, UnitaryCircuit.seq_eventCost, UnitaryCircuit.seq_eventCost,
    Multiset.card_add, Multiset.card_add]
  unfold preparationBound
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthPrepare

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthRefreshWrite

noncomputable section
open EncodedBit LengthCoordinates NumberTheory.SharedEEA

def writerBound (width : Nat) : Nat := 2 * LengthPrepare.preparationBound width + 4 * width + 2

lemma actual_writer_card (width : Nat) (field : Field) (first : Bool)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width field first capacity).eventCost.card ≤ writerBound width := by
  have before := LengthPrepare.actual_prepare_card width field first capacity
  have copy := LengthCopy.program_resources width (decide (LengthClip.narrow width)) field
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have copyCard :
      (LengthCopy.program width (decide (LengthClip.narrow width)) field).eventCost.card =
      4 * width.size + 2 := by
    rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, copy.1, copy.2.1, copy.2.2.1]
    omega
  rw [program, WordCompute.program, PredicateCompute.program_eventCost,
    Multiset.card_add, Multiset.card_nsmul, copyCard]
  unfold writerBound
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthRefreshWrite

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthRefresh

noncomputable section
open EncodedBit NumberTheory.SharedEEA

def refreshBound (width : Nat) : Nat := 4 * LengthRefreshWrite.writerBound width

lemma actual_refresh_card (width : Nat)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width capacity).eventCost.card ≤ refreshBound width := by
  have first := LengthRefreshWrite.actual_writer_card width .coefficient false capacity
  have second := LengthRefreshWrite.actual_writer_card width .coefficient true capacity
  have third := LengthRefreshWrite.actual_writer_card width .divisor true capacity
  have fourth := LengthRefreshWrite.actual_writer_card width .divisor false capacity
  simp only [program, UnitaryCircuit.seq_eventCost, Multiset.card_add]
  unfold refreshBound
  omega

lemma actual_refresh_time (width : Nat)
    (capacity : width + 3 ≤ 2 ^ ScanMetadata.addressWidth width) :
    (program width capacity).evaluatedEventDepth Resource.Event.quantumDuration ≤
      refreshBound width :=
  (UnitaryCircuit.actual_quantumTime_le_card _).trans (actual_refresh_card width capacity)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.LengthRefresh

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledBoundary

noncomputable section
open EncodedBit

private lemma predicate_gateCount_le (tail : Nat) :
    NativePredicate.gateCount tail ≤ 6 * tail + 5 := by
  unfold NativePredicate.gateCount
  split_ifs <;> omega

private lemma source_predicate_length (width : Nat) (enough : 2 ≤ width.size) :
    (BoundaryPredicate.gates width enough).length ≤ 72 * width + 27 := by
  have pair := predicate_gateCount_le (2 * width.size - 2)
  have low := BoundaryPredicate.regionGates_length_le width false
  have high := BoundaryPredicate.regionGates_length_le width true
  change _ ≤ 10 * (3 * width.size + 0) + 1 at low
  change _ ≤ 10 * (3 * width.size + 2) + 1 at high
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [BoundaryPredicate.gates_length]
  omega

private lemma predicate_card (width : Nat) (enough : 2 ≤ width.size) (inverse : Bool) :
    (predicateProgram width enough inverse).eventCost.card ≤ 6 * (72 * width + 27) := by
  have actual := ControlledSourceWord.source_card_bound width (predicateGates width enough inverse)
  have original := source_predicate_length width enough
  change _ ≤ 6 * (predicateGates width enough inverse).length at actual
  have length : (predicateGates width enough inverse).length ≤ 72 * width + 27 := by
    cases inverse <;> simpa only [predicateGates, Bool.false_eq_true, ite_false, ite_true,
      List.length_reverse] using original
  exact actual.trans (Nat.mul_le_mul_left 6 length)

private lemma exchange_card (width : Nat) :
    (BoundaryExchange.program width).eventCost.card = 3 * (width + 3) := by
  change (BoundaryExchange.sourceProgram width).eventCost.card = _
  rw [BoundaryExchange.sourceProgram, GateSpec.programList_eventCost_card]
  exact (BoundaryExchange.sourceGates_counts width).2.2

private lemma parity_card (width : Nat) :
    (TerminalBoundary.parityProgram width).eventCost.card = 1 := by
  change (TerminalBoundary.paritySourceProgram width).eventCost.card = _
  rw [TerminalBoundary.paritySourceProgram, GateSpec.programList_eventCost_card]
  rfl

private lemma body_card (width : Nat) (enough : 2 ≤ width.size) :
    (ControlledBoundaryBody.program width enough).eventCost.card ≤
      3 * (width + 3) + LengthRefresh.refreshBound width + 1 := by
  have refresh := LengthRefresh.actual_refresh_card width (TerminalBoundary.capacity width enough)
  rw [ControlledBoundaryBody.program, UnitaryCircuit.seq_eventCost,
    UnitaryCircuit.seq_eventCost, Multiset.card_add, Multiset.card_add, exchange_card, parity_card]
  omega

def boundaryBound (width : Nat) : Nat :=
  2 * (6 * (72 * width + 27)) + (3 * (width + 3) + LengthRefresh.refreshBound width + 1)

lemma actual_boundary_card (width : Nat) (enough : 2 ≤ width.size) :
    (program width enough).eventCost.card ≤ boundaryBound width := by
  have first := predicate_card width enough false
  have middle := body_card width enough
  have last := predicate_card width enough true
  change ((predicateProgram width enough false).eventCost +
    ((ControlledBoundaryBody.program width enough).eventCost +
      (predicateProgram width enough true).eventCost)).card ≤ _
  rw [Multiset.card_add, Multiset.card_add]
  unfold boundaryBound
  omega

lemma actual_boundary_time (width : Nat) (enough : 2 ≤ width.size) :
    (program width enough).evaluatedEventDepth Resource.Event.quantumDuration ≤
      boundaryBound width :=
  (UnitaryCircuit.actual_quantumTime_le_card _).trans (actual_boundary_card width enough)

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledBoundary
