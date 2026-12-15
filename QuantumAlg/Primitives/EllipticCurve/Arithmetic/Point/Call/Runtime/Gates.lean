/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Runtime.Ports
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Resources

/-!
# Literal runtime save and recomputation on the complete Window bank

The same physical modulus word, native padding and history are shared by each
actual product. Save appends the original complete-width false-selector copy.
Recomputation has a separately emitted native adjoint. No gate list depends on
a classical modulus value, a mask outcome, or a mathematical correctness proof.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open EncodedBit GateSpec

/-- Place actual native instructions beside the complete retained address and selector suffix. -/
def placeGates (w : Nat) (gates : List (GateSpec (RuntimeWorkspace.prefixEncoding w (w + 1)))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  (gates.map (GateSpec.prodLeft (RuntimeBank.suffixEncoding w))).map
    (RuntimeBank.nativeView w).placeGate

lemma placeGates_step (w : Nat)
    (gates : List (GateSpec (RuntimeWorkspace.prefixEncoding w (w + 1))))
    (state : RuntimeBank.Prefix w) :
    stepList (placeGates w gates) state =
      let next := stepList gates (state.1, state.2.1)
      (next.1, (next.2, state.2.2)) := by
  rw [placeGates, FullPlacement.placeGates_step]
  unfold FullPlacement.step
  rw [GateSpec.stepList_prodLeft]
  rfl

lemma placeGates_events (w : Nat)
    (gates : List (GateSpec (RuntimeWorkspace.prefixEncoding w (w + 1)))) :
    (placeGates w gates).map (GateSpec.event .empty) = gates.map (GateSpec.event .empty) := by
  unfold placeGates
  rw [List.map_map]
  simp only [Function.comp_def, FullPlacement.placeGate_event]
  exact GateSpec.map_event_prodLeft (oracles := .empty) (RuntimeBank.suffixEncoding w) gates

/-- The real E/N-controlled runtime product, with each dirty-control lowering charged. -/
def productGates (w : Nat) (words : RuntimeCoordinates.Ports) (kind : Kind) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  placeGates w (RuntimeControlled.gates (Nat.le_succ w) words (controlledPorts w words kind))

lemma productGates_step (w : Nat) (words : RuntimeCoordinates.Ports) (kind : Kind)
    (state : RuntimeBank.Prefix w) :
    stepList (productGates w words kind) state =
      if (selector w kind).bit.get state.2.1 then
        let next := stepList (RuntimeNative.gates (Nat.le_succ w) words) (state.1, state.2.1)
        (next.1, (next.2, state.2.2))
      else state := by
  rw [productGates, placeGates_step, RuntimeControlled.gates_step]
  change (let next := if (selector w kind).bit.get state.2.1 then
      stepList (RuntimeNative.gates (Nat.le_succ w) words) (state.1, state.2.1)
    else (state.1, state.2.1); (next.1, (next.2, state.2.2))) = _
  split <;> rfl

/-- The actual selector is retained even when its selected product modifies the payload. -/
lemma productGates_control (w : Nat) (words : RuntimeCoordinates.Ports) (kind : Kind)
    (state : RuntimeBank.Prefix w) :
    (selector w kind).bit.get (stepList (productGates w words kind) state).2.1 =
      (selector w kind).bit.get state.2.1 := by
  rw [productGates, placeGates_step]
  exact RuntimeControlled.control_preserved (Nat.le_succ w) words
    (controlledPorts w words kind) (state.1, state.2.1)

/-- The original full Y-to-A false-selector copy leaves every arithmetic-bank system alone. -/
def inactiveGates (w : Nat) (kind : Kind) : List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  placeGates w ((Word.NegativeCopy.gates (Save.Inactive.Selected.layout (selector w kind))).map
    (GateSpec.prodRight (RuntimeWorkspace.encoding w)))

lemma inactiveGates_step (w : Nat) (kind : Kind) (state : RuntimeBank.Prefix w) :
    stepList (inactiveGates w kind) state =
      (state.1, (Save.Inactive.Selected.step (selector w kind) state.2.1, state.2.2)) := by
  rw [inactiveGates, placeGates_step]
  exact congrArg
    (fun next : RuntimeWorkspace.Data w × Frame.Raw (w + 1) =>
      (next.1, (next.2, state.2.2)))
    (GateSpec.stepList_prodRight (RuntimeWorkspace.encoding w)
      (Word.NegativeCopy.gates (Save.Inactive.Selected.layout (selector w kind)))
      (state.1, state.2.1))

/-- Actual modular save followed by the complete original false-selector copy. -/
def saveGates (w : Nat) (kind : Kind) : List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  productGates w saveWords kind ++ inactiveGates w kind

/-- The fixed quantum product used before the common full-mask correction. -/
def phaseGates (w : Nat) (kind : Kind) : List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  productGates w phaseWords kind

/-- No bounds, cleanliness or zero high-word premise is needed when arithmetic is inactive. -/
lemma saveGates_inactive (w : Nat) (kind : Kind) (state : RuntimeBank.Prefix w)
    (inactive : (selector w kind).bit.get state.2.1 = false) :
    stepList (saveGates w kind) state =
      (state.1, (Save.Inactive.Selected.step (selector w kind) state.2.1, state.2.2)) := by
  rw [saveGates, GateSpec.stepList_append, productGates_step, inactive]
  exact inactiveGates_step w kind state

/-- On the active sector the appended complete-width copy is identity on its real input. -/
lemma saveGates_active (w : Nat) (kind : Kind) (state : RuntimeBank.Prefix w)
    (active : (selector w kind).bit.get state.2.1 = true) :
    stepList (saveGates w kind) state = stepList (productGates w saveWords kind) state := by
  rw [saveGates, GateSpec.stepList_append, inactiveGates_step]
  rw [Save.Inactive.Selected.step_active _ _
    ((productGates_control w saveWords kind state).trans active)]

/-- Inactive recomputation is exact identity on all complete original labels. -/
lemma phaseGates_inactive (w : Nat) (kind : Kind) (state : RuntimeBank.Prefix w)
    (inactive : (selector w kind).bit.get state.2.1 = false) :
    stepList (phaseGates w kind) state = state := by
  rw [phaseGates, productGates_step, inactive]
  rfl

def saveProgram (w : Nat) (kind : Kind) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (saveGates w kind)

def phaseProgram (w : Nat) (kind : Kind) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (phaseGates w kind)

/-- This adjoint reverses only the literal quantum product, never a classical history. -/
def reverseProgram (w : Nat) (kind : Kind) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum :=
  (phaseProgram w kind).dagger (AlgorithmGate.oracleFreeAdjoints .empty)

lemma saveProgram_realizes (w : Nat) (kind : Kind)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (saveProgram w kind) environment
      (stepList (saveGates w kind)) :=
  realizesList (QubitLayout.canonical _) .empty (saveGates w kind) environment

lemma phaseProgram_realizes (w : Nat) (kind : Kind)
    (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (RuntimeBank.prefixEncoding w) (phaseProgram w kind) environment
      (stepList (phaseGates w kind)) :=
  realizesList (QubitLayout.canonical _) .empty (phaseGates w kind) environment

/-- Placement retains every actual native elementary event, in the emitted order. -/
lemma saveGates_events (w : Nat) (kind : Kind) :
    (saveGates w kind).map (GateSpec.event .empty) =
      (RuntimeControlled.gates (Nat.le_succ w) saveWords
        (controlledPorts w saveWords kind)).map (GateSpec.event .empty) ++
      (Word.NegativeCopy.gates (Save.Inactive.Selected.layout (selector w kind))).map
        (GateSpec.event .empty) := by
  rw [saveGates, List.map_append, productGates, placeGates_events,
    inactiveGates, placeGates_events]
  exact congrArg
    (fun tail => (RuntimeControlled.gates (Nat.le_succ w) saveWords
      (controlledPorts w saveWords kind)).map (GateSpec.event .empty) ++ tail)
    (GateSpec.map_event_prodRight (oracles := .empty) (RuntimeWorkspace.encoding w)
      (Word.NegativeCopy.gates (Save.Inactive.Selected.layout (selector w kind))))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
