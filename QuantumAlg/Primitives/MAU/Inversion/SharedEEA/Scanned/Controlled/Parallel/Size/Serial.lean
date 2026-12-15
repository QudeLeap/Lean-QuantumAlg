/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.QuantumTime
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Initialization
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Completion
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Shift
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Phase

/-! # Relate serial EEA syntax to its exact unit-duration ledger -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit

private lemma nativeList_size_time {Data : Type} {encoding : BinaryLabelEncoding Data}
    (physical : QubitLayout encoding.width) (gates : List (GateSpec encoding)) :
    (GateSpec.programList physical .empty gates).size =
      2 * (GateSpec.programList physical .empty gates).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  rw [GateSpec.gateSpec_programList_size, GateSpec.programList_quantumTime]

private lemma sourceWord_size_time (width : Nat)
    (gates : List (GateSpec (SharedEEA.encoding width))) :
    (ControlledSourceWord.program width gates).size =
      2 * (ControlledSourceWord.program width gates).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 :=
  nativeList_size_time (QubitLayout.canonical _) (ControlledSourceWord.selectedGates width gates)

lemma shift_size_time (width : Nat) (selected : Bool) :
    (ControlledShiftBlock.program width selected).size =
      2 * (ControlledShiftBlock.program width selected).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 :=
  nativeList_size_time (QubitLayout.canonical _) (ControlledShiftBlock.gates width selected)

private lemma predicated_size_time (width : Nat)
    (prepare middle : List (GateSpec (SharedEEA.encoding width))) :
    (ControlledPredicated.program width prepare middle).size =
      2 * (ControlledPredicated.program width prepare middle).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 :=
  nativeList_size_time (QubitLayout.canonical _) (ControlledPredicated.gates width prepare middle)

lemma load_size_time (modulus : Nat) :
    (ControlledInitialization.loadProgram modulus).size =
      2 * (ControlledInitialization.loadProgram modulus).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  unfold ControlledInitialization.loadProgram
  exact sourceWord_size_time _ _

lemma initialization_size_time (modulus : Nat) :
    (ControlledInitialization.program modulus).size =
      2 * (ControlledInitialization.program modulus).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  unfold ControlledInitialization.program
  exact sourceWord_size_time _ _

lemma completion_size_time (modulus : Nat) :
    (ControlledCompletion.program modulus).size =
      2 * (ControlledCompletion.program modulus).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  unfold ControlledCompletion.program
  exact sourceWord_size_time _ _

lemma unload_size_time (modulus : Nat) :
    (ControlledCompletion.unloadProgram modulus).size =
      2 * (ControlledCompletion.unloadProgram modulus).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  unfold ControlledCompletion.unloadProgram
  exact sourceWord_size_time _ _

lemma phase_size_time (width : Nat) (enough : 2 ≤ width.size) (zero : Bool) :
    (ControlledPhaseUpdates.program width enough zero).size =
      2 * (ControlledPhaseUpdates.program width enough zero).evaluatedEventDepth
        Resource.Event.quantumDuration + 1 := by
  unfold ControlledPhaseUpdates.program
  exact predicated_size_time _ _ _

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
