/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Addition.HRS.Endpoint.Execution
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Middle
import all QuantumAlg.Primitives.MAU.Addition.HRS.OneDirty.Resources
import all QuantumAlg.Primitives.MAU.Addition.HRS.OneDirty.Base
import all QuantumAlg.Primitives.MAU.Addition.HRS.OneDirty
import all QuantumAlg.Primitives.MAU.Addition.HRS.Bridge.Program
import all QuantumAlg.Primitives.MAU.Addition.HRS.Recursive.Step
import all QuantumAlg.Primitives.MAU.Addition.HRS.Recursive.Placement
import all QuantumAlg.Primitives.MAU.Addition.HRS.JoinPlacement
import all QuantumAlg.Primitives.MAU.Addition.HRS.IncrementPlacement
import all QuantumAlg.Primitives.MAU.Addition.HRS.Carry.Placement
import all QuantumAlg.Primitives.MAU.Addition.HRS.Controlled.Complement
import all QuantumAlg.Primitives.MAU.Addition.HRS.Split

/-! # Stored syntax count of the actual recursive HRS constant adder -/

namespace QuantumAlg.MAU.Addition.HRS

open EncodedBit.GateSpec UnitaryCircuit

private lemma increment_size (low high extra : Nat) (same : extra + high = low) :
    (alignedIncrement low high extra same).size =
      2 * (alignedIncrement low high extra same).eventCost.card + 1 := by
  subst low
  exact gateSpec_programList_size_eventCard _ _ _

private lemma carry_size (low high extra : Nat) (same : (low - 2) + extra = high)
    (constant : Fin (2 ^ low)) :
    (alignedCarry low high extra same constant).size =
      2 * (alignedCarry low high extra same constant).eventCost.card + 1 := by
  subst high
  exact gateSpec_programList_size_eventCard _ _ _

private lemma complement_size (low high : Nat) :
    (controlledComplementProgram low high).size =
      2 * (controlledComplementProgram low high).eventCost.card + 1 :=
  gateSpec_programList_size_eventCard _ _ _

private lemma bridge_size (width : Nat) (constant : Fin (2 ^ lowWidth width)) :
    (recursiveBridgeProgram width constant).size =
      2 * (recursiveBridgeProgram width constant).eventCost.card + 11 := by
  simp only [recursiveBridgeProgram, unitaryCircuit_seq_size, seq_eventCost, Multiset.card_add,
    increment_size, carry_size, complement_size]
  omega

private lemma cast_size {source target : Nat} (same : source = target)
    (body : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical source).toQuantum) :
    (castCanonicalQubitWidth same body).size = body.size := by
  subst target
  rfl

private lemma low_size (low high : Nat) (body : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (oneDirtyEncoding low).width).toQuantum) :
    (placeLowChild low high body).size = 1 + body.size := by
  rw [placeLowChild, cast_size, unitaryCircuit_onCanonicalBinarySuffix_size]

private lemma high_size (low high : Nat) (body : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (oneDirtyEncoding high).width).toQuantum) :
    (placeHighChild low high body).size = 1 + body.size := by
  change 1 + (body.relabel (binaryMiddleShift high low)).size = 1 + body.size
  rw [unitaryCircuit_relabel_size]

/-- Every stored node is counted, including both child placements and the base identity. -/
lemma hrsOneDirty_size (width : Nat) (constant : Fin (2 ^ width)) :
    (oneDirtyProgram width constant).size =
      2 * (oneDirtyProgram width constant).eventCost.card + (1 + 16 * (width - 1)) := by
  induction width using Nat.strong_induction_on with
  | h width ih =>
    by_cases base : width ≤ 1
    · rw [oneDirtyProgram, dite_eq_left base]
      have small : width - 1 = 0 := by omega
      rw [small]
      exact gateSpec_programList_size_eventCard _ _ _
    · have decreasing := hrsSplit_decreases width (by omega)
      have split := hrsSplit_width_sum width
      have lowPositive : 0 < lowWidth width := by unfold lowWidth; omega
      have highPositive : 0 < highWidth width := by unfold highWidth; omega
      conv_lhs => rw [oneDirtyProgram, dite_eq_right base]
      rw [hrsOneDirty_event_count, ite_eq_right base]
      simp only [recursiveStepProgram, joinProgram, cast_size, unitaryCircuit_seq_size,
        low_size, high_size, bridge_size, ih _ decreasing.1, ih _ decreasing.2]
      omega

/-- The independent public-width allowance includes all recursive control and placement nodes. -/
public def codeSizeLimit (width : Nat) : Nat :=
  2 * (width * (39 * Nat.clog 2 width + 1)) + 16 * max 1 width + 2

/-- The actual borrowed-bit adder fits the closed static allowance at all widths. -/
public lemma algorithm_codeSize_le (width : Nat) (constant : Fin (2 ^ width)) :
    (algorithm width constant).run.code.size ≤ codeSizeLimit width := by
  change 1 + (nativeProgram width constant).size ≤ codeSizeLimit width
  rw [nativeProgram, Execution.unitaryOfEqualWires_size, hrsOneDirty_size]
  have counted := hrsOneDirty_event_count_bound width constant
  unfold codeSizeLimit
  omega

end QuantumAlg.MAU.Addition.HRS
