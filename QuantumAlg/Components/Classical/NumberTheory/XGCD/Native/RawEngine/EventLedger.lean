/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Resources
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth
import Mathlib.Tactic.Abel

/-! # Literal label multiplicities of the widened native XGCD engine -/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native

open Execution ClassicalAlgorithms.NumberTheory

noncomputable section

private def nativeEvent (model : ExecutionModel) [BitWord.Selected model]
    (label : Resource.ClassicalOpLabel) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) label)

private lemma literal_width_after_widening (width : Nat) :
    ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth (width + 1) = width + 3 := by
  rw [ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq,
    max_eq_right (Nat.succ_le_succ (Nat.zero_le width))]

variable (model : ExecutionModel) [BitWord.Selected model]

private def initializationLedger (width coefficient : Nat) : ResourcePool model :=
  ResourcePool.ofCounts [
    (nativeEvent model (.wordUnary .copy width), 2),
    (nativeEvent model (.wordUnary .increment coefficient), 2),
    (nativeEvent model (.wordBinary .equal width), 1),
    (nativeEvent model (.bit .not), 1)]

private def activeLedger (width coefficient : Nat) : ResourcePool model :=
  ResourcePool.ofCounts [
    (nativeEvent model (.divRem width width), 1),
    (nativeEvent model (.wordResize width coefficient), 1),
    (nativeEvent model (.wordBinary .mulLow coefficient), 2),
    (nativeEvent model (.wordBinary .sub coefficient), 2),
    (nativeEvent model (.wordUnary .copy coefficient), 4),
    (nativeEvent model (.wordUnary .copy width), 2),
    (nativeEvent model (.wordBinary .equal width), 1),
    (nativeEvent model (.bit .not), 1)]

private def outputLedger (width coefficient : Nat) : ResourcePool model :=
  ResourcePool.ofCounts [
    (nativeEvent model (.wordUnary .copy width), 1),
    (nativeEvent model (.wordUnary .copy coefficient), 2)]

private lemma split_two_native {m : ExecutionModel} (event : Resource.Event m) :
    ResourcePool.singleton event 2 = ResourcePool.singleton event + ResourcePool.singleton event :=
  Multiset.replicate_add 1 1 event

private lemma split_four_native {m : ExecutionModel} (event : Resource.Event m) :
    ResourcePool.singleton event 4 =
      ResourcePool.singleton event 2 + ResourcePool.singleton event 2 :=
  Multiset.replicate_add 2 2 event

private lemma widened_initialization_literal (width : Nat) :
    ResourcePool.ofList (initializationEvents model (width + 1)) =
      initializationLedger model (width + 1) (width + 3) := by
  simp [initializationEvents, literal_width_after_widening, initializationLedger, nativeEvent,
    ResourcePool.ofCounts, split_two_native, add_assoc]

private lemma widened_active_literal (width : Nat) :
    ResourcePool.ofList (activeEvents model (width + 1)) =
      activeLedger model (width + 1) (width + 3) := by
  simp [activeEvents, coefficientUpdateEvents, literal_width_after_widening, activeLedger,
    nativeEvent, ResourcePool.ofCounts, split_four_native, split_two_native]
  abel

private lemma widened_output_literal (width : Nat) :
    ResourcePool.ofList (rawOutputEvents model (width + 1)) =
      outputLedger model (width + 1) (width + 3) := by
  simp [rawOutputEvents, literal_width_after_widening, outputLedger, nativeEvent,
    ResourcePool.ofCounts, split_two_native]

/-- The widened raw envelope uses numeric widths and explicit finite ledgers. -/
private lemma widened_raw_event_ledger (width : Nat) :
    rawEnvelope model (width + 1) =
      initializationLedger model (width + 1) (width + 3) +
        (ResourcePool.scale (2 * (width + 1) + 1) (activeLedger model (width + 1) (width + 3)) +
          outputLedger model (width + 1) (width + 3)) := by
  unfold rawEnvelope Euclid.gcdFuel
  rw [widened_initialization_literal, widened_active_literal, widened_output_literal]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native
