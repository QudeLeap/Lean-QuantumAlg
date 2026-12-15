/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Correctness
import all QuantumAlg.Components.Encoded.BitGates.QubitPrimitive

/-!
# Clean-work quantum control of the complete modular addition
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

namespace Controlled

open QuantumAlg.EncodedBit GateSpec

abbrev SelectedRegisters (params : Parameters) := (Registers params) × (Bool × Bool)

private def flagEncoding : BinaryLabelEncoding (Bool × Bool) :=
  BinaryLabelEncoding.prod BinaryLabelEncoding.bool BinaryLabelEncoding.bool

abbrev selectorEncoding (params : Parameters) : BinaryLabelEncoding (SelectedRegisters params) :=
  BinaryLabelEncoding.prod (encoding params) flagEncoding

/-- The two caller bits are included in the physical component width. -/
lemma controlledAddition_width (params : Parameters) : (selectorEncoding params).width = 2 *
    (width params) + 3 := by
  change (width params) + (width params) + 1 + (1 + 1) = 2 * (width params) + 3; omega

private def flagSelector : EncodedBit flagEncoding :=
  BinaryLabelEncoding.prodLeftBit BinaryLabelEncoding.bool BinaryLabelEncoding.bool
    BinaryLabelEncoding.boolBit

private def flagWork : EncodedBit flagEncoding :=
  BinaryLabelEncoding.prodRightBit BinaryLabelEncoding.bool BinaryLabelEncoding.bool
    BinaryLabelEncoding.boolBit

def selectorBit (params : Parameters) : EncodedBit (selectorEncoding params) :=
  BinaryLabelEncoding.prodRightBit (encoding params) flagEncoding flagSelector

def controlWorkBit (params : Parameters) : EncodedBit (selectorEncoding params) :=
  BinaryLabelEncoding.prodRightBit (encoding params) flagEncoding flagWork

private def liftedAdditionGates (params : Parameters) : List (GateSpec (selectorEncoding params)) :=
  (additionGates params).map (GateSpec.prodLeft flagEncoding)

private lemma selector_disjoint (params : Parameters) (gate : GateSpec (selectorEncoding params))
    (present : gate ∈ (liftedAdditionGates params)) : bitDisjoint (selectorBit params) gate := by
  obtain ⟨original, _present, rfl⟩ := List.mem_map.mp present
  exact bitDisjoint_prodLeft_rightBit (encoding params) flagEncoding flagSelector original

private lemma work_disjoint (params : Parameters) (gate : GateSpec (selectorEncoding params))
    (present : gate ∈ (liftedAdditionGates params)) : bitDisjoint (controlWorkBit params) gate := by
  obtain ⟨original, _present, rfl⟩ := List.mem_map.mp present
  exact bitDisjoint_prodLeft_rightBit (encoding params) flagEncoding flagWork original

private lemma selector_work_ne (params : Parameters) : (selectorBit params).wire ≠ (controlWorkBit
    params).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (encoding params).width + 0 = (encoding params).width + 1 at positions
  omega

/-- The selector and work are actual native coordinates on the extended caller frame. -/
def controlledAdditionGates (params : Parameters) : List (GateSpec (selectorEncoding params)) :=
  controlledListWithWorkGates (selectorBit params) (controlWorkBit params) (liftedAdditionGates
    params)
    (selector_disjoint params) (work_disjoint params) (selector_work_ne params)

def controlledAdditionProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (selectorEncoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (controlledAdditionGates params)

/-- Literal action on every incoming label, including work labels outside the clean contract. -/
def controlledAdditionStep (params : Parameters) : (SelectedRegisters params) → (SelectedRegisters
    params) :=
  stepList (controlledAdditionGates params)

private lemma lifted_step (params : Parameters) (state : (SelectedRegisters params)) :
    stepList (liftedAdditionGates params) state = ((additionStep params) state.1, state.2) := by
  rw [liftedAdditionGates, stepList_prodLeft, additionGates_step]

/-- Actual control lowering preserves every caller bit when its selector is false. -/
lemma controlledAddition_of_selector_false (params : Parameters) (state : (SelectedRegisters
    params))
    (disabled : state.2.1 = false) : (controlledAdditionStep params) state = state :=
  controlledListWithWorkStep_eq_self_of_control_false (selectorBit params) (controlWorkBit params)
    (liftedAdditionGates params) (selector_disjoint params) (work_disjoint params)
      (selector_work_ne params) state disabled

/-- A true quantum selector and the supplied clean work execute the complete original body. -/
lemma controlledAddition_of_selector_true (params : Parameters) (state : (SelectedRegisters params))
    (selected : state.2.1 = true) (clean : state.2.2 = false) :
    (controlledAdditionStep params) state = ((additionStep params) state.1, state.2) := by
  have actual := controlledListWithWorkStep_eq_stepList_of_control_true
    (selectorBit params) (controlWorkBit params) (liftedAdditionGates params) (selector_disjoint
      params) (work_disjoint params)
    (selector_work_ne params) state selected clean
  exact actual.trans ((lifted_step params) state)

/-- Both quantum words, the original reduction flag and control-lowering work have exact outputs. -/
lemma controlledAddition_clean_canonical (params : Parameters) (left right : (Word params))
    (leftCanonical : (Canonical params) left) (rightCanonical : (Canonical params) right)
      (selected : Bool) :
    (controlledAdditionStep params) (((left, right), false), (selected, false)) =
      (((left, if selected then (modularSumWord params) left right else right), false),
        (selected, false)) := by
  cases selected with
  | false =>
      exact (controlledAddition_of_selector_false params) _ rfl
  | true =>
      have actual := (controlledAddition_of_selector_true params)
        (((left, right), false), (true, false)) rfl rfl
      rw [(addition_clean_canonical params) left right leftCanonical rightCanonical] at actual
      exact actual

/-- The same actual list realizes its full-frame action with every relative phase retained. -/
lemma controlledAddition_realizes (params : Parameters) (environment :
    OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (selectorEncoding params) (controlledAdditionProgram params) environment
      (controlledAdditionStep params) :=
  realizesList (QubitLayout.canonical _) .empty (controlledAdditionGates params) environment

private lemma lifted_eventCost (params : Parameters) :
    (programList (QubitLayout.canonical (selectorEncoding params).width) .empty
      (liftedAdditionGates params)).eventCost = (additionProgram params).eventCost := by
  rw [programList_eventCost, additionProgram, programList_eventCost,
    liftedAdditionGates, map_event_prodLeft]

end Controlled

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
