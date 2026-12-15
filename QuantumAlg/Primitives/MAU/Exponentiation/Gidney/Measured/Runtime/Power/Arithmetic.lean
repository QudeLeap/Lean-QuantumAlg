/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Arithmetic

/-! # Actual paid selected-power arithmetic support

Only public widths/positions and physical placement construct code. The original
base and full modulus remain actual reads; unit powers and inverse values are
interpretations of the real returned Store, never constructor promises.
-/

namespace QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
noncomputable section
open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
attribute [local instance] Classical.decEq
variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The original native record returns the actual copied or squared word. -/
lemma square_value (current : CWriteRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (before : Store ctx × services.HiddenState)
    (positive : 0 < (before.1.read modulus).toNat)
    (fitted : (before.1.read modulus).toNat ≤ 2 ^ width) :
    ((squareRecord (oracles := oracles) (services := services)
      current modulus before).1.1.read (NativePower.wordRead current)).toNat =
    (before.1.read (NativePower.wordRead current)).toNat *
      (before.1.read (NativePower.wordRead current)).toNat % (before.1.read modulus).toNat :=
  NativePower.nativePower_scopedMultiply_toNat (model := Model oracles services)
    (NativePower.wordRead current) (NativePower.wordRead current) modulus current before.1
    positive fitted

/-- The original native record returns the actual copied or squared word. -/
lemma prefix_value_zero (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (before : Store ctx × services.HiddenState) :
    (prefixRecord (oracles := oracles) (services := services)
      base modulus current 0 before).1.1.read (NativePower.wordRead current) =
      before.1.read base :=
  Store.read_applyOp_output before.1 (loadOp base current)

/-- The original native record returns the actual copied or squared word. -/
lemma prefix_value_succ (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (current : CWriteRef ctx (.unsignedWord width)) (index : Nat)
    (before : Store ctx × services.HiddenState) :
    (prefixRecord (oracles := oracles) (services := services)
      base modulus current (index + 1) before).1 =
    (squareRecord (oracles := oracles) (services := services) current modulus
      (prefixRecord (oracles := oracles) (services := services)
        base modulus current index before).1).1 := by
  change (fun (state : Store ctx × services.HiddenState) =>
      (squareRecord (oracles := oracles) (services := services)
        current modulus state).1)^[index + 1] _ = _
  rw [Function.iterate_succ_apply']
  rfl

/-- Zero squares still perform the real base copy before any measured multiplication. -/
lemma entered_zero_value (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (original : Store ctx × services.HiddenState) :
    (enteredResult (oracles := oracles) (services := services) base modulus 0 original).1.1.read
      (NativePower.wordRead (Row.weightCell ctx width)) = original.1.read base :=
  (prefix_value_zero (Row.underWeight base width) (Row.underWeight modulus width)
    (Row.weightCell ctx width) (Row.entered original.1 width, original.2)).trans
      (Store.read_pushWorkspace_underWorkspace original.1 _ _ _ base)

/-- The next actual square reads the same current word twice and returns its exact remainder. -/
lemma entered_succ_value (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ width) :
    ((enteredResult (oracles := oracles) (services := services)
      base modulus (index + 1) original).1.1.read
      (NativePower.wordRead (Row.weightCell ctx width))).toNat =
    ((enteredResult (oracles := oracles) (services := services) base modulus index
      original).1.1.read
      (NativePower.wordRead (Row.weightCell ctx width))).toNat *
    ((enteredResult (oracles := oracles) (services := services) base modulus index
      original).1.1.read
      (NativePower.wordRead (Row.weightCell ctx width))).toNat % (original.1.read modulus).toNat
        := by
  have actual := square_value (oracles := oracles) (services := services)
    (Row.weightCell ctx width) (Row.underWeight modulus width)
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
    (by rw [enteredResult_read]; exact positive)
    (by rw [enteredResult_read]; exact fitted)
  change ((prefixRecord _ _ _ (index + 1) _).1.1.read _).toNat = _
  rw [prefix_value_succ]
  simp only [enteredResult_read] at actual
  simpa only [enteredResult] using actual

/-- The real final label belongs to Prepared on the actual computed power reference. -/
def finalLabel (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment)
    (original : Store ctx × services.HiddenState) (state : Data) : Data :=
  Prepared.finalLabel layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1 state



/-- Canonical unit squares agree with the next independently defined binary power. -/
private lemma unit_square_power (modulus : Nat) (positive : 0 < modulus)
    (unit : (ZMod modulus)ˣ) (index : Nat) :
    ((unit ^ (2 ^ index) : (ZMod modulus)ˣ) : ZMod modulus).val *
      ((unit ^ (2 ^ index) : (ZMod modulus)ˣ) : ZMod modulus).val % modulus =
      ((unit ^ (2 ^ (index + 1)) : (ZMod modulus)ˣ) : ZMod modulus).val := by
  let : NeZero modulus := ⟨by omega⟩
  rw [show 2 ^ (index + 1) = 2 ^ index + 2 ^ index by rw [pow_succ, Nat.mul_two],
    pow_add, Units.val_mul, ZMod.val_mul]

/-- The actual copied and repeatedly squared word is the original unit's selected public power. -/
lemma entered_power_value (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (index : Nat)
    (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ width)
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val) :
    ((enteredResult (oracles := oracles) (services := services)
      base modulus index original).1.1.read (NativePower.wordRead (Row.weightCell ctx
        width))).toNat =
    ((unit ^ (2 ^ index) : (ZMod (original.1.read modulus).toNat)ˣ) :
      ZMod (original.1.read modulus).toNat).val := by
  induction index with
  | zero =>
      simpa only [pow_zero, pow_one] using
        (congrArg CShape.Value.toNat
          (entered_zero_value (oracles := oracles) (services := services)
            base modulus original)).trans baseValue
  | succ index inductionHypothesis =>
      rw [entered_succ_value base modulus index original positive fitted, inductionHypothesis]
      exact unit_square_power _ positive unit index

/-- Paid prefix and paid inverse multiplication yield the selected controlled canonical power. -/
lemma power_positive_values
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment)
    (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val)
    (state : Data) (ready : MAC.Ready layout (original.1.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (original.1.read modulus).toNat)
    (targetZero : (layout.targetWord state).toNat = 0) :
    (layout.sourceWord (finalLabel layout base modulus index environment original state)).toNat =
      (if layout.control.get state then
        (((unit ^ (2 ^ index) : (ZMod (original.1.read modulus).toNat)ˣ) :
          ZMod (original.1.read modulus).toNat).val * (layout.sourceWord state).toNat) %
            (original.1.read modulus).toNat else (layout.sourceWord state).toNat) ∧
    (layout.targetWord (finalLabel layout base modulus index environment original state)).toNat =
      0 := by
  have value := entered_power_value (oracles := oracles) (services := services)
    base modulus index original positive fitted unit baseValue
  have same : ((enteredResult (oracles := oracles) (services := services)
      base modulus index original).1.1.read (Row.underWeight modulus (width + 1))).toNat =
      (original.1.read modulus).toNat :=
    congrArg CShape.Value.toNat (enteredResult_read base modulus index original modulus)
  have actual := Prepared.prepared_positive_values (ctx := Row.weightCtx ctx (width + 1))
    layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment (enteredResult (oracles := oracles)
      (services := services) base modulus index original).1
    (by rw [enteredResult_read]; exact positive) (by rw [enteredResult_read]; exact fitted)
    (Prepared.unitAtRead same (unit ^ (2 ^ index)))
    (value.trans (Prepared.unitAtRead_value same (unit ^ (2 ^ index))).symm) state
    (by rw [enteredResult_read]; exact ready)
    (by rw [enteredResult_read]; exact sourceBound) targetZero
  simpa only [finalLabel, enteredResult_read, value] using actual

/-- Every original helper, flag, control and outside wire is preserved on the same bank. -/
lemma power_positive_frame
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment)
    (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (original.1.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (original.1.read modulus).toNat) :
    let final := finalLabel layout base modulus index environment original state
    (∀ helper, (layout.clean helper).get final = (layout.clean helper).get state) ∧
      layout.flag.get final = layout.flag.get state ∧
      layout.control.get final = layout.control.get state ∧
      (∀ observed : Fin encoding.width, (∀ port, (layout.bit port).wire ≠ observed) →
        (encoding.encode final).val.testBit (WireAddress.bitIndex observed).val =
          (encoding.encode state).val.testBit (WireAddress.bitIndex observed).val) := by
  have actual := Prepared.prepared_positive_frame (oracles := oracles)
      (services := services) (ctx := Row.weightCtx ctx (width + 1))
    layout (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment (enteredResult (oracles := oracles)
      (services := services) base modulus index original).1
    (by rw [enteredResult_read]; exact positive) (by rw [enteredResult_read]; exact fitted)
    state (by rw [enteredResult_read]; exact ready)
    (by rw [enteredResult_read]; exact sourceBound)
  exact actual


/-- The same actual nonzero power outcome acts coherently beside every original reference. -/
lemma power_positive_action
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2))) (index : Nat)
    (environment : (Model oracles services).Environment)
    (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1)) :
    let chosen := positiveActual (oracles := oracles) (services := services) layout physical
      sameWires base modulus index environment
    let current := NativePower.wordRead (Row.weightCell ctx (width + 1))
    let source := Row.underWeight modulus (width + 1)
    let loaded := (enteredResult (oracles := oracles) (services := services) base modulus index
      original).1
    let prepared := (Prepared.produced current source environment loaded).1.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (Index : Type) [Fintype Index]
        (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
      (∀ label, MAC.Ready layout (original.1.read modulus).toNat (state label)) →
      (∀ label, layout.control.get (state label) = true →
        (layout.sourceWord (state label)).toNat < (original.1.read modulus).toNat) →
      (referenceLift Reference (chosen.2.2.operator original outcome)).applyVec
        (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun label => finalLabel layout base modulus index environment original (state label))
        reference
        (fun label => (amplitude label * MAC.prefixScalar (oracles := oracles)
          (services := services) (Prepared.under current (width + 1))
          (Prepared.under source (width + 1)) prepared (width + 1) le_rfl) *
          MAC.prefixScalar (oracles := oracles) (services := services)
            (NativePower.wordRead (Row.weightCell
              (Prepared.preparedCtx (Row.weightCtx ctx (width + 1)) (width + 1)) (width + 1)))
            (Row.underWeight (Prepared.under source (width + 1)) (width + 1))
            (Negative.prepared
              (ClassicalRoutines.NumberTheory.Checked.Native.decisionRead
                (Prepared.inverseCell (Row.weightCtx ctx (width + 1)) (width + 1)))
              (Prepared.under source (width + 1)) prepared) (width + 1) le_rfl) := by
  dsimp only
  intro outcome
  rw [power_operator]
  have actual := Prepared.prepared_positive_action (ctx := Row.weightCtx ctx (width + 1))
    layout physical (scope_wires physical sameWires)
    (NativePower.wordRead (Row.weightCell ctx (width + 1)))
    (Row.underWeight modulus (width + 1)) environment
    (enteredResult (oracles := oracles) (services := services) base modulus index original).1
    (by rw [enteredResult_read]; exact positive) (by rw [enteredResult_read]; exact fitted)
    outcome.2
  simp only [enteredResult_read] at actual
  exact actual

end
end QuantumAlg.MAU.Exponentiation.Gidney.Measured.Runtime.Power
