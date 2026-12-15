/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Components.Encoded.BitGates.Realization

/-!
# Actual parameterized transfer between the digit enable and resident N

Both directions retain every original point, address and selector-deficit
system. Division uses the temporary N only when its genuine selector starts
zero. Multiplication must keep its genuine N instead. The elementary programs
and complete-label laws below describe the actual paid transfer; they do not
construct an arithmetic backend or assume that a measured high mask is zero.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Control

noncomputable section

open QuantumAlg.EncodedBit
open QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

private lemma toggle_flip_comm {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} (ports : Word.OneDirtyLayout (encoding := encoding) count)
    (observed : EncodedBit encoding)
    (sourceNe : ∀ index, observed.wire ≠ (ports.source.bit index).wire) (state : Data) :
    Enable.toggleStep ports (observed.flip state) =
      observed.flip (Enable.toggleStep ports state) := by
  have unchanged : (∀ index, (ports.source.bit index).get (observed.flip state) = false) ↔
      (∀ index, (ports.source.bit index).get state = false) := by
    apply forall_congr'
    intro index
    rw [get_flip_of_wire_ne observed (ports.source.bit index) (sourceNe index)]
  dsimp only [Enable.toggleStep]
  by_cases zero : ∀ index, (ports.source.bit index).get state = false
  · rw [ite_eq_left (unchanged.mpr zero), ite_eq_left zero]
  · have noMatch : ¬ ∀ index, (ports.source.bit index).get (observed.flip state) = false :=
      fun matched => zero (unchanged.mp matched)
    rw [ite_eq_right noMatch, ite_eq_right zero]
    exact flip_comm ports.output observed state

/-- The same original independent N system, lifted through the complete window bank. -/
def normalBit (capacity : Nat) : EncodedBit (Window.encoding capacity) :=
  Window.pointBit capacity (Frame.normalBit capacity)

lemma normalBit_wire (capacity : Nat) :
    (normalBit capacity).wire.val =
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 1 := by
  rw [normalBit, Window.pointBit_wire, Frame.normalBit_wire]

variable (capacity : Nat)

lemma flag_normal_ne : (Enable.outputBit capacity).wire ≠ (normalBit capacity).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (Window.poolPrefixBit capacity ⟨1, by decide⟩).wire.val = _ at positions
  rw [Window.poolPrefixBit_wire, normalBit_wire] at positions
  have scannedWidth : (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width =
      (MAU.Inversion.SharedEEA.encoding capacity).width + Window.poolWordWidth capacity + 1 := by
    change (MAU.Inversion.SharedEEA.encoding capacity).width +
      ((capacity.size + 1) + ((capacity.size + 1) + 1)) = _
    unfold Window.poolWordWidth
    omega
  have frameWidth : (Frame.encoding capacity).width =
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 3 := rfl
  split_ifs at positions <;> omega

private lemma normal_digit_ne (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) :
    (normalBit capacity).wire ≠ (Window.digitBit capacity stream width bounded index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [normalBit_wire, Window.digitBit_wire] at positions
  have frameWidth : (Frame.encoding capacity).width =
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 3 := rfl
  split_ifs at positions <;> omega

def digitEnabled (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) : Bool :=
  !decide (∀ index, (Window.digitBit capacity stream width bounded index).get state = false)

def copyGate : GateSpec (Window.encoding capacity) :=
  .cnot (Enable.outputBit capacity) (normalBit capacity) (flag_normal_ne capacity)

def copyStep : Window.Raw capacity → Window.Raw capacity := cnotStep (Enable.outputBit capacity)
  (normalBit capacity)

lemma copyStep_flag (state : Window.Raw capacity) :
    (Enable.outputBit capacity).get (copyStep capacity state) = (Enable.outputBit capacity).get
      state :=
  cnotStep_get_of_target_ne _ _ _ (flag_normal_ne capacity).symm state

lemma copyStep_normal (state : Window.Raw capacity) :
    (normalBit capacity).get (copyStep capacity state) =
      ((normalBit capacity).get state ^^ (Enable.outputBit capacity).get state) :=
  cnotStep_get_target _ _ state

lemma digitEnabled_copy (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    digitEnabled capacity stream width bounded (copyStep capacity state) =
      digitEnabled capacity stream width bounded state := by
  unfold digitEnabled
  simp only [copyStep, cnotStep_get_of_target_ne (Enable.outputBit capacity) (normalBit capacity)
    (Window.digitBit capacity stream width bounded _) (normal_digit_ne capacity stream width
      bounded _)]

lemma toggle_normal_comm (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    Enable.step capacity stream width bounded ((normalBit capacity).flip state) =
      (normalBit capacity).flip (Enable.step capacity stream width bounded state) :=
  toggle_flip_comm (Enable.layout capacity stream width bounded) (normalBit capacity)
    (normal_digit_ne capacity stream width bounded) state

def prepareGates (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    List (GateSpec (Window.encoding capacity)) :=
  [copyGate capacity] ++ (Enable.gates capacity stream width bounded).reverse

def restoreGates (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    List (GateSpec (Window.encoding capacity)) :=
  Enable.gates capacity stream width bounded ++ [copyGate capacity]

def prepareStep (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) : Window.Raw capacity :=
  Enable.step capacity stream width bounded (copyStep capacity state)

def restoreStep (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) : Window.Raw capacity :=
  copyStep capacity (Enable.step capacity stream width bounded state)

def prepareProgram (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty (prepareGates capacity stream width bounded)

def restoreProgram (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty (restoreGates capacity stream width bounded)

lemma prepareGates_step (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    GateSpec.stepList (prepareGates capacity stream width bounded) state =
      prepareStep capacity stream width bounded state := by
  rw [prepareGates, GateSpec.stepList_append]
  change GateSpec.stepList (Enable.toggleGates (Enable.layout capacity stream width
    bounded)).reverse
    (copyStep capacity state) = prepareStep capacity stream width bounded state
  rw [Enable.toggleGates_reverse_step]
  rfl

lemma restoreGates_step (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    GateSpec.stepList (restoreGates capacity stream width bounded) state =
      restoreStep capacity stream width bounded state := by
  rw [restoreGates, GateSpec.stepList_append]
  change copyStep capacity (GateSpec.stepList (Enable.toggleGates (Enable.layout capacity stream
    width bounded))
    state) = _
  rw [Enable.toggleGates_step]
  rfl

lemma prepare_realizes (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Window.encoding capacity) (prepareProgram capacity stream width
      bounded) environment
      (prepareStep capacity stream width bounded) :=
  GateSpec.realizesList_congrStep (QubitLayout.canonical _) .empty _
    (prepareGates_step capacity stream width bounded) environment

lemma restore_realizes (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (Window.encoding capacity) (restoreProgram capacity stream width
      bounded) environment
      (restoreStep capacity stream width bounded) :=
  GateSpec.realizesList_congrStep (QubitLayout.canonical _) .empty _
    (restoreGates_step capacity stream width bounded) environment

/-- The exact complete state has F restored; only the temporary external N may be flipped. -/
lemma prepare_after_enable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (clean : Window.CleanSelectorPool state) :
    prepareStep capacity stream width bounded (Enable.step capacity stream width bounded state) =
      if digitEnabled capacity stream width bounded state then (normalBit capacity).flip state
        else state := by
  have flag : (Enable.outputBit capacity).get (Enable.step capacity stream width bounded state) =
      digitEnabled capacity stream width bounded state :=
    Enable.step_output_of_zero capacity stream width bounded state (Enable.outputBit_clean
      capacity state clean)
  unfold prepareStep copyStep cnotStep
  rw [flag]
  split
  · exact (toggle_normal_comm capacity stream width bounded _).trans
      (congrArg (normalBit capacity).flip (Enable.step_step capacity stream width bounded state))
  · exact Enable.step_step capacity stream width bounded state

/-- The actual selector pool, including any paid deficit systems, is restored by the prefix. -/
lemma prepare_after_enable_cleanPool (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (clean : Window.CleanSelectorPool state) :
    Window.CleanSelectorPool
      (prepareStep capacity stream width bounded (Enable.step capacity stream width bounded
        state)) := by
  rw [prepare_after_enable capacity stream width bounded state clean]
  split
  · exact clean
  · exact clean

/-- Temporary N is the complete digit predicate, independently of its address MSB. -/
lemma prepare_after_enable_normal (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (clean : Window.CleanSelectorPool state)
    (normalZero : (normalBit capacity).get state = false) :
    (normalBit capacity).get
      (prepareStep capacity stream width bounded (Enable.step capacity stream width bounded
        state)) =
        digitEnabled capacity stream width bounded state := by
  rw [prepare_after_enable capacity stream width bounded state clean]
  cases enabled : digitEnabled capacity stream width bounded state <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, get_flip_self,
      normalZero, Bool.not_false]

/-- Every physical coordinate outside F and N keeps its original value through the prefix. -/
lemma prepare_other (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (observed : EncodedBit (Window.encoding capacity)) (outsideF : (Enable.outputBit
      capacity).wire ≠ observed.wire)
    (outsideN : (normalBit capacity).wire ≠ observed.wire) (state : Window.Raw capacity) :
    observed.get (prepareStep capacity stream width bounded state) = observed.get state :=
  (Enable.step_other capacity stream width bounded observed outsideF (copyStep capacity
    state)).trans
    (cnotStep_get_of_target_ne _ _ observed outsideN state)

lemma restore_flag (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (zero : (Enable.outputBit capacity).get state = false) :
    (Enable.outputBit capacity).get (restoreStep capacity stream width bounded state) =
      digitEnabled capacity stream width bounded state :=
  (copyStep_flag capacity (Enable.step capacity stream width bounded state)).trans
    (Enable.step_output_of_zero capacity stream width bounded state zero)

/-- The same paid toggle/CNOT clears temporary N and returns the original live digit enable. -/
lemma restore_normal_zero (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) (zero : (Enable.outputBit capacity).get state = false)
    (normal : (normalBit capacity).get state = digitEnabled capacity stream width bounded state) :
    (normalBit capacity).get (restoreStep capacity stream width bounded state) = false := by
  have flag : (Enable.outputBit capacity).get (Enable.step capacity stream width bounded state) =
      digitEnabled capacity stream width bounded state :=
    Enable.step_output_of_zero capacity stream width bounded state zero
  exact (copyStep_normal capacity (Enable.step capacity stream width bounded state)).trans
    ((congrArg₂ Bool.xor (Enable.step_other capacity stream width bounded (normalBit capacity)
      (flag_normal_ne capacity) state) flag).trans (by rw [normal, Bool.xor_self]))

lemma restore_other (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (observed : EncodedBit (Window.encoding capacity)) (outsideF : (Enable.outputBit
      capacity).wire ≠ observed.wire)
    (outsideN : (normalBit capacity).wire ≠ observed.wire) (state : Window.Raw capacity) :
    observed.get (restoreStep capacity stream width bounded state) = observed.get state :=
  (cnotStep_get_of_target_ne _ _ observed outsideN
    (Enable.step capacity stream width bounded state)).trans
      (Enable.step_other capacity stream width bounded observed outsideF state)


/-- The two actual transfer directions cancel on every complete label. -/
lemma restore_prepare (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    restoreStep capacity stream width bounded
      (prepareStep capacity stream width bounded state) = state := by
  unfold restoreStep prepareStep
  rw [Enable.step_step]
  exact cnotStep_cnotStep (Enable.outputBit capacity) (normalBit capacity)
    (flag_normal_ne capacity) state

/-- Cancellation also holds in the opposite order without cleanliness premises. -/
lemma prepare_restore (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Window.Raw capacity) :
    prepareStep capacity stream width bounded
      (restoreStep capacity stream width bounded state) = state := by
  unfold restoreStep prepareStep copyStep
  rw [cnotStep_cnotStep (Enable.outputBit capacity) (normalBit capacity)
    (flag_normal_ne capacity)]
  exact Enable.step_step capacity stream width bounded state


end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Control
