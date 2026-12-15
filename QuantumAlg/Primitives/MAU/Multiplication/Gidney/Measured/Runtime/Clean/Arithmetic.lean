/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Swap.Semantics
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Native
import all QuantumAlg.Util.Nat.FixedWidth.Unit.Word.Negative

/-!
# Coherent clean-multiplication action from actual operand reads

The real coefficient and inverse-reference reads represent a mathematical
unit and its inverse only in the interpretation theorem. No mathematical
validity witness selects syntax or suppresses any instruction. The source
becomes the canonical product and the original zero target is restored.
Source canonicality is required only on enabled labels; disabled control admits
every original source word.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean

noncomputable section

open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- Canonical negative inverse multiplication cancels modulo every positive natural modulus. -/
lemma canonical_inverse_cancel (modulus : Nat) (positive : 0 < modulus)
    (coefficient : (ZMod modulus)ˣ) (input : Nat) :
    (input + ((modulus - ((coefficient⁻¹ : (ZMod modulus)ˣ) : ZMod modulus).val % modulus) %
      modulus) * (((coefficient : ZMod modulus).val * input) % modulus)) % modulus = 0 := by
  have cancellation := Nat.FixedWidth.negativeUnitProduct_add_cancel modulus positive
      coefficient input
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using cancellation

/-- The first real MAC label uses the original stored coefficient and full public source order. -/
def firstLabel (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx) (state : Data) :
        Data :=
  MAC.prefixLabel (oracles := oracles) (services := services)
    layout coefficient modulus store (width + 1) le_rfl state

/-- The actual native swap acts on the complete returned first-MAC label. -/
def exchanged (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx) (state : Data) :
        Data :=
  GateSpec.stepList layout.swapWordGates
    (firstLabel (oracles := oracles) (services := services) layout coefficient modulus store state)

/-- The final negative MAC label uses its actual prepared inverse-coefficient store. -/
def finalLabel (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx) (state : Data) :
        Data :=
  MAC.prefixLabel (oracles := oracles) (services := services)
    layout (NativePower.wordRead (Row.weightCell ctx (width + 1))) (Row.underWeight modulus
        (width + 1))
    (Negative.prepared inverse modulus store) (width + 1) le_rfl
    (exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state)

/-- The real swap needs a canonical original source only when its control is enabled. -/
lemma exchanged_ready (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat) (fitted : (store.read modulus).toNat ≤ 2 ^
        (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (store.read modulus).toNat) :
    MAC.Ready layout (store.read modulus).toNat
      (exchanged (oracles := oracles) (services := services)
        layout coefficient modulus store state) := by
  have first := MAC.mac_prefix_label (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready (width + 1) le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro helper
    rw [exchanged, layout.swapWordGates_clean]
    exact first.2.1.1 helper
  · rw [exchanged, layout.swapWordGates_flag]
    exact first.2.1.2.1
  · rw [exchanged, layout.swapWordGates_targetWord]
    split
    · rename_i enabled
      have originalControl : layout.control.get (firstLabel (oracles := oracles)
          (services := services) layout coefficient modulus store state) =
          layout.control.get state := first.1.control
      have active : layout.control.get state = true := originalControl.symm.trans enabled
      simpa only [firstLabel, first.1.source] using sourceBound active
    · exact first.2.1.2.2

/-- The actual exchanged readouts keep the original control and exchange only enabled words. -/
lemma clean_exchanged_readouts
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state) :
    let first := firstLabel (oracles := oracles) (services := services)
      layout coefficient modulus store state
    let swapped := exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state
    layout.control.get swapped = layout.control.get state ∧
      layout.sourceWord swapped =
        (if layout.control.get state then layout.targetWord first else layout.sourceWord state) ∧
      layout.targetWord swapped =
        (if layout.control.get state then layout.sourceWord state else layout.targetWord first)
            := by
  dsimp only
  have frame : layout.FrameInvariant state (firstLabel (oracles := oracles)
      (services := services) layout coefficient modulus store state) :=
    (MAC.mac_prefix_label (oracles := oracles) (services := services)
      layout coefficient modulus store positive fitted state ready (width + 1) le_rfl).1
  refine ⟨?_, ?_, ?_⟩
  · exact (layout.swapWordGates_control _).trans frame.control
  · change layout.sourceWord (GateSpec.stepList layout.swapWordGates _) = _
    rw [layout.swapWordGates_sourceWord, frame.control, frame.source]
  · change layout.targetWord (GateSpec.stepList layout.swapWordGates _) = _
    rw [layout.swapWordGates_targetWord, frame.control, frame.source]

/-- The first actual MAC adds the stored coefficient to a genuine zero target. -/
lemma clean_first_target_value
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (targetZero : (layout.targetWord state).toNat = 0) :
    (layout.targetWord (firstLabel (oracles := oracles) (services := services)
      layout coefficient modulus store state)).toNat =
      if layout.control.get state then
        ((store.read coefficient).toNat * (layout.sourceWord state).toNat) %
          (store.read modulus).toNat else 0 := by
  have full := MAC.mac_prefix_full_value (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready
  exact full.trans (by rw [targetZero, Nat.zero_add])

/-- The actual negative MAC retains the source word returned by the native swap. -/
lemma clean_final_source (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (store.read modulus).toNat) :
    layout.sourceWord (finalLabel (oracles := oracles) (services := services)
      layout coefficient inverse modulus store state) =
    layout.sourceWord (exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state) := by
  have swappedReady := exchanged_ready (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready sourceBound
  have sameModulus := Negative.negative_prepared_read inverse modulus store modulus
  exact (MAC.mac_prefix_label (oracles := oracles) (services := services)
    layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) (Negative.prepared inverse modulus store)
    (by rw [sameModulus]; exact positive) (by rw [sameModulus]; exact fitted)
    (exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state)
    (by rw [sameModulus]; exact swappedReady) (width + 1) le_rfl).1.source

/-- The final scalar equality comes from the real five-write preparation and actual negative MAC. -/
lemma clean_final_target_value (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1))
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (store.read modulus).toNat) :
    let swapped := exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state
    (layout.targetWord (finalLabel (oracles := oracles) (services := services)
      layout coefficient inverse modulus store state)).toNat =
      if layout.control.get swapped then
        ((layout.targetWord swapped).toNat +
          (((store.read modulus).toNat - (store.read inverse).toNat %
            (store.read modulus).toNat) % (store.read modulus).toNat) *
              (layout.sourceWord swapped).toNat) % (store.read modulus).toNat
      else (layout.targetWord swapped).toNat := by
  exact Negative.negative_full_value (oracles := oracles) (services := services)
    layout inverse modulus store positive fitted
    (exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state)
    (exchanged_ready layout coefficient modulus store positive fitted state ready sourceBound)

/-- Actual coefficient and inverse reads yield the canonical controlled product and clean zero
target. -/
lemma clean_positive_values (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width
    + 1))
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat) (fitted : (store.read modulus).toNat ≤ 2 ^
        (width + 1))
    (unit : (ZMod (store.read modulus).toNat)ˣ)
    (coefficientRead : (store.read coefficient).toNat = (unit : ZMod (store.read
        modulus).toNat).val)
    (inverseRead : (store.read inverse).toNat = ((unit⁻¹ : (ZMod (store.read modulus).toNat)ˣ) :
      ZMod (store.read modulus).toNat).val)
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (store.read modulus).toNat)
    (targetZero : (layout.targetWord state).toNat = 0) :
    (layout.sourceWord (finalLabel (oracles := oracles) (services := services)
      layout coefficient inverse modulus store state)).toNat =
        (if layout.control.get state then
          ((store.read coefficient).toNat * (layout.sourceWord state).toNat) %
            (store.read modulus).toNat else (layout.sourceWord state).toNat) ∧
      (layout.targetWord (finalLabel (oracles := oracles) (services := services)
        layout coefficient inverse modulus store state)).toNat = 0 := by
  have exchangedValues := clean_exchanged_readouts (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready
  have firstValue := clean_first_target_value (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready targetZero
  have finalSource := clean_final_source (oracles := oracles) (services := services)
    layout coefficient inverse modulus store positive fitted state ready sourceBound
  have finalValue := clean_final_target_value (oracles := oracles) (services := services)
    layout coefficient inverse modulus store positive fitted state ready sourceBound
  constructor
  · refine (congrArg BitVec.toNat finalSource).trans ?_
    rw [exchangedValues.2.1]
    by_cases enabled : layout.control.get state = true
    · simpa only [enabled, ite_true] using firstValue
    · simp only [enabled, Bool.false_eq_true, ite_false]
  · refine finalValue.trans ?_
    rw [exchangedValues.1, exchangedValues.2.1, exchangedValues.2.2]
    by_cases enabled : layout.control.get state = true
    · simp only [enabled, ite_true]
      rw [firstValue.trans (ite_eq_left enabled), coefficientRead, inverseRead]
      exact canonical_inverse_cancel _ positive unit _
    · simp only [enabled, Bool.false_eq_true, ite_false]
      exact firstValue.trans (ite_eq_right enabled)

/-- The original native swap preserves every amplitude and arbitrary reference label. -/
lemma swap_coherent (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : oracles.Interpretation) (store : Store ctx)
    (Reference : Register) (Index : Type) [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    (referenceLift Reference ((native physical sameWires layout.swapWordGates).matrix
      environment : HilbertOperator ctx.register)).applyVec
        (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun index => GateSpec.stepList layout.swapWordGates (state index)) reference amplitude
            := by
  rw [Scope.lift_unitary]
  have nativeAction := Instruction.nativeWord_actual_coherent_reference
    (operations := BitWord.model) (services := ClassicalOracleModel.empty) (records := 0)
    physical sameWires Fin.elim0 environment layout.swapWordGates store ((), ())
    state reference amplitude
  simpa only [Scope.coherentVector, Instruction.wordActualKraus, Instruction.actualKraus,
    native, one_mul] using nativeAction

/-- The same actual nonzero record acts coherently through all three physical stages. -/
lemma clean_positive_action (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width
    + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat) (fitted : (store.read modulus).toNat ≤ 2 ^
        (width + 1)) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      ∀ (Reference : Register) (Index : Type) [Fintype Index]
        (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
      (∀ index, MAC.Ready layout (store.read modulus).toNat (state index)) →
      (∀ index, layout.control.get (state index) = true →
        (layout.sourceWord (state index)).toNat < (store.read modulus).toNat) →
      (referenceLift Reference (chosen.2.2.operator (store, hidden) outcome)).applyVec
        (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun index => finalLabel (oracles := oracles) (services := services)
          layout coefficient inverse modulus store (state index)) reference
        (fun index => (amplitude index * MAC.prefixScalar (oracles := oracles)
          (services := services) coefficient modulus store (width + 1) le_rfl) *
            MAC.prefixScalar (oracles := oracles) (services := services)
              (NativePower.wordRead (Row.weightCell ctx (width + 1))) (Row.underWeight modulus
                  (width + 1))
              (Negative.prepared inverse modulus store) (width + 1) le_rfl) := by
  dsimp only
  intro hidden outcome
  rw [clean_positive_operator]
  rcases MAC.mac_actual_action (width := width + 1) physical sameWires layout coefficient modulus
    environment store positive fitted hidden outcome.1 with firstZero | firstAction
  · left; rw [firstZero, mul_zero]
  rcases Negative.negative_actual_action (width := width + 1) physical sameWires layout inverse
      modulus
    environment store positive fitted hidden outcome.2.2 with lastZero | lastAction
  · left; rw [lastZero, zero_mul, zero_mul]
  right
  intro Reference Index _ state reference amplitude ready sourceBound
  rw [referenceLift_mul, HilbertOperator.mul_applyVec, referenceLift_mul,
    HilbertOperator.mul_applyVec]
  rw [firstAction Reference Index state reference amplitude ready]
  rw [swap_coherent layout physical sameWires environment.quantum store]
  have sameModulus := Negative.negative_prepared_read inverse modulus store modulus
  have preparedReady : ∀ index, MAC.Ready layout
      ((Negative.prepared inverse modulus store).read (Row.underWeight modulus (width + 1))).toNat
      (exchanged (oracles := oracles) (services := services)
        layout coefficient modulus store (state index)) := by
    intro index
    rw [sameModulus]
    exact exchanged_ready layout coefficient modulus store positive fitted
      (state index) (ready index) (sourceBound index)
  exact lastAction Reference Index _ reference _ preparedReady

/-- The actual clean action retains every original helper, flag, control and outside-wire
readout. -/
lemma clean_positive_frame (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (store : Store ctx)
    (positive : 0 < (store.read modulus).toNat)
    (fitted : (store.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (store.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (store.read modulus).toNat) :
    let final := finalLabel (oracles := oracles) (services := services)
      layout coefficient inverse modulus store state
    (∀ helper, (layout.clean helper).get final = (layout.clean helper).get state) ∧
      layout.flag.get final = layout.flag.get state ∧
      layout.control.get final = layout.control.get state ∧
      (∀ observed : Fin encoding.width, (∀ port, (layout.bit port).wire ≠ observed) →
        (encoding.encode final).val.testBit (WireAddress.bitIndex observed).val =
          (encoding.encode state).val.testBit (WireAddress.bitIndex observed).val) := by
  have first := MAC.mac_prefix_label (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready (width + 1) le_rfl
  have swappedReady := exchanged_ready (oracles := oracles) (services := services)
    layout coefficient modulus store positive fitted state ready sourceBound
  have sameModulus := Negative.negative_prepared_read inverse modulus store modulus
  have last := MAC.mac_prefix_label (oracles := oracles) (services := services)
    layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) (Negative.prepared inverse modulus store)
    (by rw [sameModulus]; exact positive) (by rw [sameModulus]; exact fitted)
    (exchanged (oracles := oracles) (services := services)
      layout coefficient modulus store state)
    (by rw [sameModulus]; exact swappedReady) (width + 1) le_rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro helper
    exact (last.1.clean helper).trans (ready.1 helper).symm
  · exact last.2.1.2.1.trans ready.2.1.symm
  · exact last.1.control.trans ((layout.swapWordGates_control _).trans first.1.control)
  · intro observed outside
    exact (last.1.outside observed outside).trans
      ((layout.swapWordGates_outside _ observed outside).trans
        (first.1.outside observed outside))

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
