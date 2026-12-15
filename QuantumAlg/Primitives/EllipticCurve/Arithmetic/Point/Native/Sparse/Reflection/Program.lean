/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Arithmetic
import all QuantumAlg.Primitives.MAU.Addition.Gidney.PivotFlip
import all QuantumAlg.Components.Encoded.BitGates.Dirty.Control

/-!
# Actual coherently controlled pivot reflection with arbitrary retained work

The literal Gidney pivot-reflection word is lowered instruction by instruction
under the same retained outer control. The borrowed work bit and both original
Gidney flag/helper bits are restored for every whole binary input. No bit value
selects circuit syntax and no workspace initialization is assumed.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Native.SparseReflection
noncomputable section

open EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Addition

variable {Rest : Type} (rest : BinaryLabelEncoding Rest)

abbrev encoding (width : Nat) : BinaryLabelEncoding (Gidney.Registers width × Rest) :=
  .prod (Gidney.encoding width) rest

def retainedBit (width : Nat) (bit : EncodedBit rest) : EncodedBit (encoding rest width) :=
  BinaryLabelEncoding.prodRightBit (Gidney.encoding width) rest bit

private lemma retained_ne (width : Nat) (first second : EncodedBit rest)
    (different : first.wire ≠ second.wire) :
    (retainedBit rest width first).wire ≠ (retainedBit rest width second).wire := by
  intro same
  apply different
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (Gidney.encoding width).width + first.wire.val =
    (Gidney.encoding width).width + second.wire.val at positions
  exact Nat.add_left_cancel positions

private lemma lifted_disjoint (width : Nat) (bit : EncodedBit rest)
    (pivot : Fin (2 ^ width + 1)) :
    ∀ gate, gate ∈ (Gidney.pivotGates width pivot).map (GateSpec.prodLeft rest) →
      bitDisjoint (retainedBit rest width bit) gate := by
  intro gate present
  obtain ⟨source, _, rfl⟩ := List.mem_map.mp present
  exact bitDisjoint_prodLeft_rightBit (Gidney.encoding width) rest bit source

/-- Every original pivot instruction has a real coherent control with paid dirty-work lowering. -/
def gates (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) : List (GateSpec (encoding rest width)) :=
  listWithDirtyControl (retainedBit rest width control) (retainedBit rest width work)
    ((Gidney.pivotGates width pivot).map (GateSpec.prodLeft rest))
    (lifted_disjoint rest width control pivot) (lifted_disjoint rest width work pivot)
    (retained_ne rest width control work different)

def program (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) :
    UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding rest width).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates rest width pivot control work different)

/-- Complete native action on every input, with the same original retained subsystem. -/
lemma gates_step (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest) :
    stepList (gates rest width pivot control work different) state =
      if control.get state.2 then (Gidney.pivotOutput pivot state.1, state.2) else state := by
  have actual := listWithDirtyControl_step (retainedBit rest width control)
    (retainedBit rest width work) ((Gidney.pivotGates width pivot).map (GateSpec.prodLeft rest))
    (lifted_disjoint rest width control pivot) (lifted_disjoint rest width work pivot)
    (retained_ne rest width control work different) state
  rw [stepList_prodLeft, Gidney.gidneyPivotGates_step] at actual
  exact actual

/-- Inactive inputs admit all original binary word, flag, helper and retained values. -/
lemma gates_inactive (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest)
    (inactive : control.get state.2 = false) :
    stepList (gates rest width pivot control work different) state = state := by
  rw [gates_step, inactive]
  rfl

/-- All retained systems, including outer control and arbitrary borrowed work, are restored. -/
lemma gates_retained (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest) :
    (stepList (gates rest width pivot control work different) state).2 = state.2 := by
  rw [gates_step]
  split <;> rfl

/-- The original internal comparison flag is restored independently of its initial value. -/
lemma gates_flag (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest) :
    (stepList (gates rest width pivot control work different) state).1.1 = state.1.1 := by
  rw [gates_step]
  split <;> rfl

/-- The original HRS helper is restored independently of its initial value. -/
lemma gates_helper (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest) :
    (stepList (gates rest width pivot control work different) state).1.2.2 = state.1.2.2 := by
  rw [gates_step]
  split <;> rfl

/-- The entire original word has the actual selected or inactive finite reflection. -/
lemma gates_target (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (state : Gidney.Registers width × Rest) :
    (stepList (gates rest width pivot control work different) state).1.2.1 =
      if control.get state.2 then Nat.FixedWidth.pivotWordOutput pivot state.1.2.1
        else state.1.2.1 := by
  rw [gates_step]
  split <;> rfl

/-- Canonical X has exactly the original E-controlled p-minus-one-minus-X value. -/
lemma gates_target_value (width : Nat) (pivot : Fin (2 ^ width + 1))
    (control work : EncodedBit rest) (different : control.wire ≠ work.wire)
    (state : Gidney.Registers width × Rest) (canonical : state.1.2.1.val < pivot.val) :
    (stepList (gates rest width pivot control work different) state).1.2.1.val =
      if control.get state.2 then pivot.val - 1 - state.1.2.1.val else state.1.2.1.val :=
  (congrArg Fin.val (gates_target rest width pivot control work different state)).trans
    (controlled_pivot_value pivot (control.get state.2) state.1.2.1 canonical)

/-- The exact selected/inactive output remains below the same original modulus. -/
lemma gates_target_canonical (width : Nat) (pivot : Fin (2 ^ width + 1))
    (control work : EncodedBit rest) (different : control.wire ≠ work.wire)
    (state : Gidney.Registers width × Rest) (canonical : state.1.2.1.val < pivot.val) :
    (stepList (gates rest width pivot control work different) state).1.2.1.val < pivot.val := by
  rw [gates_target]
  exact controlled_pivot_canonical pivot (control.get state.2) state.1.2.1 canonical

/-- The actual emitted gates realize the full coherent action without a phase allowance. -/
lemma program_realizes (width : Nat) (pivot : Fin (2 ^ width + 1)) (control work : EncodedBit rest)
    (different : control.wire ≠ work.wire) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding rest width)
      (program rest width pivot control work different) environment
      (fun state => if control.get state.2 then
        (Gidney.pivotOutput pivot state.1, state.2) else state) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _
    (gates_step rest width pivot control work different) environment

end
end Point.Native.SparseReflection
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
