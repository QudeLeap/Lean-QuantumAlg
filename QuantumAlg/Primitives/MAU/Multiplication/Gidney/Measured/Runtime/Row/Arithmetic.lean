/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Accumulate.Frame

/-!
# Actual runtime row weight and complete original modular action

The paid aliased product is the canonical residue of the stored coefficient
and public basis weight. The same Capacity operator acts on the original
selected source bit and target accumulator, retaining all source, dirty,
helper, flag, outside-wire and arbitrary Reference information. Positive
fitted moduli include one, even values and the full dyadic capacity.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row

noncomputable section

open Execution Execution.Instrument ClassicalRoutines ClassicalRoutines.Modular
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Real loading and alias-safe multiplication compute the canonical weight from their input Store.
-/
lemma row_preparation_value (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (weight : CWriteRef ctx (.unsignedWord width))
    (coefficientFree : weight.key ∉ coefficient.storageKeys)
    (modulusFree : weight.key ∉ modulus.storageKeys) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    ((preparationStep (oracles := oracles) (services := services)
      selector coefficient modulus weight store).1.read
        (NativePower.wordRead weight)).toNat =
      (store.read coefficient).toNat * 2 ^ selector.val % (store.read modulus).toNat := by
  let loaded := (ConstantWord.foldStep
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) weight
    (List.ofFn (ConstantWord.constantBits width (2 ^ selector.val))) store).1
  have modulusRead : loaded.read modulus = store.read modulus :=
    ConstantWord.constantWord_fold_read_other
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight _ modulus modulusFree store
  have coefficientRead : loaded.read coefficient = store.read coefficient :=
    ConstantWord.constantWord_fold_read_other
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight _ coefficient coefficientFree store
  have basis : (loaded.read (NativePower.wordRead weight)).toNat = 2 ^ selector.val := by
    exact (ConstantWord.constantWord_read
      (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      weight (2 ^ selector.val) store).trans
        (Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) selector.isLt))
  change ((NativePower.scopedMultiplyStep
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    coefficient (NativePower.wordRead weight) modulus weight loaded).1.read _).toNat = _
  rw [NativePower.nativePower_scopedMultiply_toNat
    (model := .quantum AlgorithmGate.model oracles BitWord.model services) _ _ _ _ _
    (by simpa only [modulusRead] using positive)
    (by simpa only [modulusRead] using fitted), coefficientRead, modulusRead, basis]


/-- The mathematical weight is the value of the actual returned temporary word. -/
def weightValue (selector : Fin width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) : BitVec width :=
  storedWord (NativePower.wordRead (weightCell ctx width))
    (prepared (oracles := oracles) (services := services) selector coefficient modulus store)

/-- Actual lexical freshness yields the independent residue without caller separation promises. -/
lemma row_weightValue_nat (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    (weightValue (oracles := oracles) (services := services)
      selector coefficient modulus store).toNat =
        (store.read coefficient).toNat * 2 ^ selector.val % (store.read modulus).toNat := by
  have pushed {shape : CShape} (input : CInputRef ctx shape) :
      (entered store width).read (underWeight input width) = store.read input :=
    Store.read_pushWorkspace_underWorkspace store _ _ _ input
  have result := row_preparation_value (oracles := oracles) (services := services) selector
    (underWeight coefficient width) (underWeight modulus width) (weightCell ctx width)
    (row_weight_fresh coefficient) (row_weight_fresh modulus) (entered store width)
    (by simpa only [pushed] using positive) (by simpa only [pushed] using fitted)
  simpa only [weightValue, Capacity.capacity_storedWord_toNat, prepared, pushed] using result

/-- The actual loaded weight is canonical also for modulus one and the full dyadic boundary. -/
lemma row_weightValue_lt (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    (weightValue (oracles := oracles) (services := services)
      selector coefficient modulus store).toNat < (store.read modulus).toNat := by
  rw [row_weightValue_nat selector coefficient modulus store positive fitted]
  exact Nat.mod_lt _ positive

/-- A classical cell leaves the complete register, physical basis and action predicate unchanged. -/
private lemma row_action_weight (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Capacity.Frame encoding width) (modulus : Nat) (weight : BitVec width)
    (operator : HilbertOperator ctx.register) :
    Capacity.ModularAction (ctx := weightCtx ctx width)
      physical sameWires layout modulus weight operator ↔
        Capacity.ModularAction (ctx := ctx) physical sameWires layout modulus weight operator :=
  Iff.rfl

/-- Every actual nonzero retained row has the complete Capacity action on its real paid weight. -/
lemma row_actual_action (layout : Measured.Layout encoding width) (selector : Fin width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) :
    let chosen := actual layout selector physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Capacity.ModularAction physical sameWires (frame layout selector)
        (store.read modulus).toNat
        (weightValue (oracles := oracles) (services := services) selector coefficient modulus store)
        (chosen.2.2.operator (store, hidden) outcome) := by
  dsimp only
  intro hidden outcome
  have represented :
      (storedWord (underWeight modulus width)
        (prepared (oracles := oracles) (services := services)
          selector coefficient modulus store)).toNat = (store.read modulus).toNat := by
    rw [Capacity.capacity_storedWord_toNat, row_prepared_read]
  rw [row_actual_operator]
  have action := Capacity.capacity_actual_action (ctx := weightCtx ctx width)
    physical sameWires (frame layout selector) (underWeight modulus width)
    (NativePower.wordRead (weightCell ctx width)) environment
    (prepared (oracles := oracles) (services := services) selector coefficient modulus store)
    (by simpa only [represented] using fitted)
    hidden outcome.2
  rcases action with zero | action
  · exact Or.inl zero
  · right
    have outer := (row_action_weight (ctx := ctx) physical sameWires
      (frame layout selector) _ _ _).mp action
    simpa only [represented, weightValue, selected] using outer

/-- The complete theorem-side label interprets this actual returned weight and actual modulus read.
-/
def label (layout : Measured.Layout encoding width) (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) : Data → Data :=
  Capacity.capacityLabel (frame layout selector) (store.read modulus).toNat
    (weightValue (oracles := oracles) (services := services) selector coefficient modulus store)

/-- The actual row adds the independent coefficient-times-basis residue under the original controls.
-/
lemma row_label_output (layout : Measured.Layout encoding width) (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (state : Data)
    (canonical : (layout.targetWord state).toNat < (store.read modulus).toNat)
    (clean : ∀ helper, (layout.clean helper).get state = false)
    (flag : layout.flag.get state = false) :
    (layout.targetWord (label (oracles := oracles) (services := services)
      layout selector coefficient modulus store state)).toNat =
      if layout.control.get state && (layout.source selector).get state then
        ((layout.targetWord state).toNat +
          (store.read coefficient).toNat * 2 ^ selector.val % (store.read modulus).toNat) %
            (store.read modulus).toNat else (layout.targetWord state).toNat := by
  cases width with
  | zero => exact Fin.elim0 selector
  | succ width =>
      have result := Capacity.capacity_label_output (frame layout selector)
        (store.read modulus).toNat positive fitted
        (weightValue (oracles := oracles) (services := services) selector coefficient modulus store)
        (row_weightValue_lt selector coefficient modulus store positive fitted)
        state canonical clean flag
      rw [row_weightValue_nat selector coefficient modulus store positive fitted] at result
      exact result

/-- The same actual arithmetic label restores its originally clean reduction flag. -/
lemma row_label_flag (layout : Measured.Layout encoding width) (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ width) (state : Data)
    (canonical : (layout.targetWord state).toNat < (store.read modulus).toNat)
    (clean : ∀ helper, (layout.clean helper).get state = false)
    (flag : layout.flag.get state = false) :
    layout.flag.get (label (oracles := oracles) (services := services)
      layout selector coefficient modulus store state) = false := by
  cases width with
  | zero => exact Fin.elim0 selector
  | succ width =>
      exact Capacity.capacity_label_flag (frame layout selector) (store.read modulus).toNat
        fitted (weightValue (oracles := oracles) (services := services)
          selector coefficient modulus store)
        (row_weightValue_lt selector coefficient modulus store positive fitted)
        state canonical clean flag

/-- Complete source, helper, control and arbitrary outside-wire data survive the real row action. -/
lemma row_label_frame (layout : Measured.Layout encoding width) (selector : Fin width)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) (state : Data)
    (clean : ∀ helper, (layout.clean helper).get state = false)
    (flag : layout.flag.get state = false) :
    layout.FrameInvariant state (label (oracles := oracles) (services := services)
      layout selector coefficient modulus store state) := by
  cases width with
  | zero => exact Fin.elim0 selector
  | succ width =>
      have invariant := Capacity.capacity_label_frame (frame layout selector)
        (store.read modulus).toNat (weightValue (oracles := oracles) (services := services)
          selector coefficient modulus store) state clean flag
      exact ⟨invariant.clean, layout.reductionFrame_control selector _ _ invariant,
        layout.reductionFrame_sourceWord selector _ _ invariant,
        layout.reductionFrame_outside selector _ _ invariant⟩

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Row
