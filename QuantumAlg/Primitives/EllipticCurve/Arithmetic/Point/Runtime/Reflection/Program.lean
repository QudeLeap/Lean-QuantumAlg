/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Reflection.Arithmetic
import all QuantumAlg.Components.Encoded.BitGates.Dirty.Control
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive

/-!
# Actual uniform runtime-modulus reflection with restored retained work

Only width selects code. The first operand is the real loaded quantum modulus
word; the second is the original target word. Target complement and the actual
TTK low-word adder preserve that same complete modulus without a carry workspace.
Every instruction receives the same E control with real dirty-work lowering.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.RuntimeReflection
noncomputable section

open EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Addition

/-- The original modulus is an operand, never a parameter selecting circuit syntax. -/
def bodyGates (width : Nat) : List (GateSpec (TTK.encoding width)) :=
  (TTK.Reflection.rightWord width).complementGates ++ TTK.lowRippleGates width

def bodyProgram (width : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (TTK.encoding width).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (bodyGates width)

/-- Full pair semantics hold on all binary words, including zero modulus and invalid residues. -/
lemma body_step (width : Nat) (state : TTK.Registers width) :
    stepList (bodyGates width) state =
      (state.1, TTK.Reflection.reflected state.1 state.2) := by
  rw [bodyGates, stepList_append, TTK.Reflection.complement_step, TTK.ttkLowRipple_step]
  exact complement_add_pair width state.1 state.2

/-- The two-word native program is exact on every complete quantum input. -/
lemma body_realizes (width : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (TTK.encoding width) (bodyProgram width) environment
      (fun state => (state.1, TTK.Reflection.reflected state.1 state.2)) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _ (body_step width) environment

variable {Rest : Type} (rest : BinaryLabelEncoding Rest)

abbrev encoding (width : Nat) : BinaryLabelEncoding (TTK.Registers width × Rest) :=
  .prod (TTK.encoding width) rest

def retainedBit (width : Nat) (bit : EncodedBit rest) : EncodedBit (encoding rest width) :=
  BinaryLabelEncoding.prodRightBit (TTK.encoding width) rest bit

private lemma retained_ne (width : Nat) (first second : EncodedBit rest)
    (different : first.wire ≠ second.wire) :
    (retainedBit rest width first).wire ≠ (retainedBit rest width second).wire := by
  intro same
  apply different
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (TTK.encoding width).width + first.wire.val =
    (TTK.encoding width).width + second.wire.val at positions
  exact Nat.add_left_cancel positions

private lemma lifted_disjoint (width : Nat) (bit : EncodedBit rest) :
    ∀ gate, gate ∈ (bodyGates width).map (GateSpec.prodLeft rest) →
      bitDisjoint (retainedBit rest width bit) gate := by
  intro gate present
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp present
  exact bitDisjoint_prodLeft_rightBit (TTK.encoding width) rest bit source

/-- No modulus value or operand value selects this literal full controlled native list. -/
def gates (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) : List (GateSpec (encoding rest width)) :=
  listWithDirtyControl (retainedBit rest width control) (retainedBit rest width work)
    ((bodyGates width).map (GateSpec.prodLeft rest))
    (lifted_disjoint rest width control) (lifted_disjoint rest width work)
    (retained_ne rest width control work different)

def program (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding rest width).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates rest width control work different)

/-- Complete uniform action restores the same original modulus and every retained system. -/
lemma gates_step (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest) :
    stepList (gates rest width control work different) state =
      if control.get state.2 then
        ((state.1.1, TTK.Reflection.reflected state.1.1 state.1.2), state.2) else state := by
  have actual := listWithDirtyControl_step (retainedBit rest width control)
    (retainedBit rest width work) ((bodyGates width).map (GateSpec.prodLeft rest))
    (lifted_disjoint rest width control) (lifted_disjoint rest width work)
    (retained_ne rest width control work different) state
  rw [stepList_prodLeft, body_step] at actual
  exact actual

/-- Zero and invalid modulus/input combinations are still fully unchanged when E is inactive. -/
lemma gates_inactive (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest)
    (inactive : control.get state.2 = false) :
    stepList (gates rest width control work different) state = state := by
  rw [gates_step, inactive]
  rfl

/-- The real quantum modulus operand is restored as a whole word, with no classicalization. -/
lemma gates_modulus (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest) :
    (stepList (gates rest width control work different) state).1.1 = state.1.1 := by
  rw [gates_step]
  split <;> rfl

/-- The same outer control, arbitrary dirty work and all other retained coordinates survive. -/
lemma gates_retained (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest) :
    (stepList (gates rest width control work different) state).2 = state.2 := by
  rw [gates_step]
  split <;> rfl

lemma gates_target (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest) :
    (stepList (gates rest width control work different) state).1.2 =
      if control.get state.2 then TTK.Reflection.reflected state.1.1 state.1.2 else state.1.2 := by
  rw [gates_step]
  split <;> rfl

/-- The selected canonical output is p-minus-one-minus-X; the other branch keeps all of X. -/
lemma gates_target_value (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest)
    (canonical : state.1.2.val < state.1.1.val) :
    (stepList (gates rest width control work different) state).1.2.val =
      if control.get state.2 then state.1.1.val - 1 - state.1.2.val else state.1.2.val := by
  rw [gates_target]
  cases selected : control.get state.2
  · rfl
  · exact reflected_value state.1.1 state.1.2 canonical

lemma gates_target_canonical (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : TTK.Registers width × Rest)
    (canonical : state.1.2.val < state.1.1.val) :
    (stepList (gates rest width control work different) state).1.2.val < state.1.1.val := by
  rw [gates_target]
  exact controlled_reflected_canonical state.1.1 state.1.2 (control.get state.2) canonical

/-- Actual code realizes every coherent modulus/target/control sector without a phase allowance. -/
lemma program_realizes (width : Nat) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding rest width) (program rest width control work different)
      environment (fun state => if control.get state.2 then
        ((state.1.1, TTK.Reflection.reflected state.1.1 state.1.2), state.2) else state) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _
    (gates_step rest width control work different) environment

end
end Point.RuntimeReflection
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
