/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Pattern

/-!
# Actual whole-digit nonzero toggle and its literal inverse

The generic complete-label composition is proved before all capacity and
address-width instances, including the one-control case. Both directions act
on every input label, including an arbitrary
incoming enable and arbitrary borrowed work. Initialization is needed only
when interpreting the enable output as the predicate itself.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable

noncomputable section

open QuantumAlg.EncodedBit

variable {Data : Type} {dataEncoding : BinaryLabelEncoding Data} {controls : Nat}

def toggleGates (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls) :
    List (GateSpec dataEncoding) :=
  [.x ports.output] ++ ports.patternGates (fun _ => false)

def toggleStep (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls)
    (state : Data) : Data :=
  if ∀ index, (ports.source.bit index).get state = false then state else ports.output.flip state

/-- One control retains the exact masked CNOT word, including its three charged X gates. -/
lemma toggleGates_one (ports : Word.OneDirtyLayout (encoding := dataEncoding) 1) :
    toggleGates ports = [.x ports.output, .x (ports.source.bit 0),
      .cnot (ports.source.bit 0) ports.output (ports.source_output_ne 0),
      .x (ports.source.bit 0)] := by
  simp [toggleGates, Word.OneDirtyLayout.patternGates,
    Word.OneDirtyLayout.patternMaskGates, Word.OneDirtyLayout.patternMaskIndices,
    List.ofFn_succ, Word.OneDirtyLayout.gates]

lemma toggleGates_step (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls)
    (state : Data) : GateSpec.stepList (toggleGates ports) state = toggleStep ports state := by
  rw [toggleGates, GateSpec.stepList_append]
  change GateSpec.stepList (ports.patternGates fun _ => false) (ports.output.flip state) = _
  rw [Word.OneDirtyLayout.patternGates_step]
  have invariant := ports.patternMatches_flip_output (fun _ => false) state
  by_cases zero : ∀ index, (ports.source.bit index).get state = false
  · rw [ite_eq_left (invariant.mpr zero), EncodedBit.flip_flip, toggleStep, ite_eq_left zero]
  · rw [ite_eq_right (fun matched => zero (invariant.mp matched)), toggleStep, ite_eq_right zero]

lemma toggleGates_reverse_step (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls)
    (state : Data) :
    GateSpec.stepList (toggleGates ports).reverse state = toggleStep ports state := by
  rw [toggleGates, List.reverse_append, GateSpec.stepList_append,
    Word.OneDirtyLayout.patternGates_reverse_step]
  change ports.output.flip
    (if ports.PatternMatches (fun _ => false) state then ports.output.flip state else state) = _
  by_cases zero : ∀ index, (ports.source.bit index).get state = false
  · rw [ite_eq_left zero, EncodedBit.flip_flip, toggleStep, ite_eq_left zero]
  · rw [ite_eq_right zero, toggleStep, ite_eq_right zero]

lemma toggleStep_other (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls)
    (observed : EncodedBit dataEncoding) (different : ports.output.wire ≠ observed.wire)
    (state : Data) : observed.get (toggleStep ports state) = observed.get state := by
  unfold toggleStep
  split
  · rfl
  · exact get_flip_of_wire_ne ports.output observed different state

lemma toggleStep_output (ports : Word.OneDirtyLayout (encoding := dataEncoding) controls)
    (state : Data) :
    ports.output.get (toggleStep ports state) =
      (ports.output.get state ^^
        !decide (∀ index, (ports.source.bit index).get state = false)) := by
  by_cases zero : ∀ index, (ports.source.bit index).get state = false
  · have decision : decide (∀ index, (ports.source.bit index).get state = false) = true :=
      decide_eq_true zero
    rw [toggleStep, ite_eq_left zero, decision, Bool.not_true, Bool.xor_false]
  · have decision : decide (∀ index, (ports.source.bit index).get state = false) = false :=
      decide_eq_false zero
    rw [toggleStep, ite_eq_right zero, decision, Bool.not_false, Bool.xor_true, get_flip_self]

def gates (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    List (GateSpec (encoding capacity)) :=
  toggleGates (layout capacity stream width bounded)

def step (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Raw capacity → Raw capacity :=
  toggleStep (layout capacity stream width bounded)

def program (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty (gates capacity stream width bounded)

/-- The inverse reverses this exact elementary list, including every source mask. -/
def inverseProgram (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum :=
  GateSpec.programList (QubitLayout.canonical _) .empty
    (gates capacity stream width bounded).reverse

lemma program_realizes (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity) (program capacity stream width bounded) environment
      (step capacity stream width bounded) :=
  GateSpec.realizesList_congrStep (QubitLayout.canonical _) .empty _
    (toggleGates_step (layout capacity stream width bounded)) environment

lemma inverseProgram_realizes (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding capacity)
      (inverseProgram capacity stream width bounded) environment
      (step capacity stream width bounded) :=
  GateSpec.realizesList_congrStep (QubitLayout.canonical _) .empty _
    (toggleGates_reverse_step (layout capacity stream width bounded)) environment

lemma step_step (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Raw capacity) :
    step capacity stream width bounded (step capacity stream width bounded state) = state := by
  have actual := GateSpec.stepList_reverse_stepList (gates capacity stream width bounded) state
  dsimp only [gates] at actual
  rw [toggleGates_step, toggleGates_reverse_step] at actual
  exact actual

lemma step_output (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Raw capacity) :
    (outputBit capacity).get (step capacity stream width bounded state) =
      ((outputBit capacity).get state ^^
        !decide (∀ index, (digitBit capacity stream width bounded index).get state = false)) :=
  toggleStep_output (layout capacity stream width bounded) state

/-- Only this interpretation needs the actual enable system initialized to zero. -/
lemma step_output_of_zero (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Raw capacity)
    (clean : (outputBit capacity).get state = false) :
    (outputBit capacity).get (step capacity stream width bounded state) =
      !decide (∀ index, (digitBit capacity stream width bounded index).get state = false) := by
  rw [step_output, clean, Bool.false_xor]

lemma step_other (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (observed : EncodedBit (encoding capacity))
    (different : (outputBit capacity).wire ≠ observed.wire)
    (state : Raw capacity) :
    observed.get (step capacity stream width bounded state) = observed.get state :=
  toggleStep_other (layout capacity stream width bounded) observed different state

lemma step_work (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : Raw capacity) :
    (workBit capacity).get (step capacity stream width bounded state) =
      (workBit capacity).get state :=
  step_other capacity stream width bounded (workBit capacity)
    (layout capacity stream width bounded).work_output_ne.symm state

lemma step_digit (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) (state : Raw capacity) :
    (digitBit capacity stream width bounded index).get (step capacity stream width bounded state) =
      (digitBit capacity stream width bounded index).get state :=
  step_other capacity stream width bounded _
    ((layout capacity stream width bounded).source_output_ne index).symm state

/-- The width-one digit toggles its actual independent stream control into the output. -/
lemma step_single_output (capacity : Nat) (stream : Fin 2) (state : Raw capacity) :
    (outputBit capacity).get (step capacity stream 0 (by omega) state) =
      ((outputBit capacity).get state ^^ (streamBit capacity stream).get state) := by
  rw [step_output]
  have zero_iff : (∀ index : Fin 1,
      (digitBit capacity stream 0 (by omega) index).get state = false) ↔
      (streamBit capacity stream).get state = false := by
    constructor
    · intro allZero
      simpa only [digitBit_single] using allZero 0
    · intro streamZero index
      simpa only [digitBit_single] using streamZero
  simp only [zero_iff]
  cases (streamBit capacity stream).get state <;> rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Enable
