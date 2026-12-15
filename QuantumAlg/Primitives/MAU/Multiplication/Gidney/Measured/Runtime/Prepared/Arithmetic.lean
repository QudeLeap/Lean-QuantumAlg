/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Arithmetic
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.One.Arithmetic

/-!
# Canonical products from the actual paid inverse return

The mathematical unit interprets the original coefficient read. The inverse
read is derived from the unchanged producer, including modulus one and even
full-capacity moduli. It is never an extra caller promise or a code selector.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- Equal actual natural moduli transport only the mathematical unit interpretation. -/
private def unitAtRead {actual original : Nat} (same : actual = original)
    (unit : (ZMod original)ˣ) : (ZMod actual)ˣ := same.symm ▸ unit

/-- Transport of a unit interpretation retains its canonical natural value. -/
private lemma unitAtRead_value {actual original : Nat} (same : actual = original)
    (unit : (ZMod original)ˣ) :
    (unitAtRead same unit : ZMod actual).val = (unit : ZMod original).val := by
  cases same
  rfl

/-- The inverse interpretation has the same canonical value under equal actual moduli. -/
private lemma unitAtRead_inverse_value {actual original : Nat} (same : actual = original)
    (unit : (ZMod original)ˣ) :
    (((unitAtRead same unit)⁻¹ : (ZMod actual)ˣ) : ZMod actual).val =
      ((unit⁻¹ : (ZMod original)ˣ) : ZMod original).val := by
  cases same
  rfl

/-- The actual paid return supplies both success and the inverse-unit read to Clean. -/
lemma produced_unit (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ width)
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (coefficientValue : (original.1.read coefficient).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val) :
    (produced coefficient modulus environment original).1.1.read
      (Native.decisionRead (statusCell ctx width)) = .bit true ∧
    ((produced coefficient modulus environment original).1.1.read
      (Native.decisionRead (inverseCell ctx width))).toNat =
      ((unit⁻¹ : (ZMod (original.1.read modulus).toNat)ˣ) :
        ZMod (original.1.read modulus).toNat).val := by
  have same : ((entered original.1 width).read (under modulus width)).toNat =
      (original.1.read modulus).toNat := congrArg CShape.Value.toNat (entered_read _ _)
  have innerCoefficient : ((entered original.1 width).read (under coefficient width)).toNat =
      (unitAtRead same unit : ZMod
        ((entered original.1 width).read (under modulus width)).toNat).val :=
    (congrArg CShape.Value.toNat (entered_read _ _)).trans
      (coefficientValue.trans (unitAtRead_value same unit).symm)
  have actual := Native.Shared.One.record_unit
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (ctx := preparedCtx ctx width) (under coefficient width) (under modulus width)
    (statusCell ctx width) (inverseCell ctx width) environment
    (entered original.1 width, original.2)
    (by rw [entered_read]; exact positive) (by rw [entered_read]; exact fitted)
    (unitAtRead same unit) innerCoefficient
  exact ⟨actual.1, actual.2.trans (unitAtRead_inverse_value same unit)⟩

/-- The real final label is computed by Clean from the actual producer's returned Store. -/
def finalLabel
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState) (state : Data) : Data :=
  Clean.finalLabel (oracles := oracles) (services := services) layout
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) (produced coefficient modulus environment original).1.1 state

/-- Actual paid inversion yields the controlled canonical product and clean zero target. -/
lemma prepared_positive_values
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (original.1.read modulus).toNat)ˣ)
    (coefficientValue : (original.1.read coefficient).toNat =
      (unit : ZMod (original.1.read modulus).toNat).val)
    (state : Data) (ready : MAC.Ready layout (original.1.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (original.1.read modulus).toNat)
    (targetZero : (layout.targetWord state).toNat = 0) :
    (layout.sourceWord (finalLabel layout coefficient modulus environment original state)).toNat =
      (if layout.control.get state then
        ((original.1.read coefficient).toNat * (layout.sourceWord state).toNat) %
          (original.1.read modulus).toNat else (layout.sourceWord state).toNat) ∧
    (layout.targetWord (finalLabel layout coefficient modulus environment original state)).toNat =
      0 := by
  have inverseValue := (produced_unit coefficient modulus environment original positive fitted
    unit coefficientValue).2
  have same : ((produced coefficient modulus environment original).1.1.read
      (under modulus (width + 1))).toNat = (original.1.read modulus).toNat :=
    congrArg CShape.Value.toNat (produced_read coefficient modulus environment original modulus)
  have innerCoefficient : ((produced coefficient modulus environment original).1.1.read
      (under coefficient (width + 1))).toNat =
      (unitAtRead same unit : ZMod ((produced coefficient modulus environment original).1.1.read
        (under modulus (width + 1))).toNat).val :=
    (congrArg CShape.Value.toNat
      (produced_read coefficient modulus environment original coefficient)).trans
      (coefficientValue.trans (unitAtRead_value same unit).symm)
  have innerInverse := inverseValue.trans (unitAtRead_inverse_value same unit).symm
  have actual := Clean.clean_positive_values (ctx := preparedCtx ctx (width + 1))
    (oracles := oracles) (services := services)
    layout (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) (produced coefficient modulus environment original).1.1
    (by rw [produced_read]; exact positive) (by rw [produced_read]; exact fitted)
    (unitAtRead same unit) innerCoefficient innerInverse state
    (by rw [produced_read]; exact ready)
    (by rw [produced_read]; exact sourceBound) targetZero
  simpa only [finalLabel, produced_read] using actual

/-- The actual action retains each original helper, flag, control and outside quantum wire. -/
lemma prepared_positive_frame
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (state : Data) (ready : MAC.Ready layout (original.1.read modulus).toNat state)
    (sourceBound : layout.control.get state = true →
      (layout.sourceWord state).toNat < (original.1.read modulus).toNat) :
    let final := finalLabel layout coefficient modulus environment original state
    (∀ helper, (layout.clean helper).get final = (layout.clean helper).get state) ∧
      layout.flag.get final = layout.flag.get state ∧
      layout.control.get final = layout.control.get state ∧
      (∀ observed : Fin encoding.width, (∀ port, (layout.bit port).wire ≠ observed) →
        (encoding.encode final).val.testBit (WireAddress.bitIndex observed).val =
          (encoding.encode state).val.testBit (WireAddress.bitIndex observed).val) := by
  have actual := Clean.clean_positive_frame (ctx := preparedCtx ctx (width + 1))
    (oracles := oracles) (services := services)
    layout (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) (produced coefficient modulus environment original).1.1
  simp only [produced_read] at actual
  exact actual positive fitted state ready sourceBound

/-- The same nonzero actual operator acts coherently beside any original reference register. -/
lemma prepared_positive_action
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (original : Store ctx × services.HiddenState)
    (positive : 0 < (original.1.read modulus).toNat)
    (fitted : (original.1.read modulus).toNat ≤ 2 ^ (width + 1)) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    let prepared := (produced coefficient modulus environment original).1.1
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (Index : Type) [Fintype Index]
        (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
      (∀ index, MAC.Ready layout (original.1.read modulus).toNat (state index)) →
      (∀ index, layout.control.get (state index) = true →
        (layout.sourceWord (state index)).toNat < (original.1.read modulus).toNat) →
      (referenceLift Reference (chosen.2.2.operator original outcome)).applyVec
        (Scope.coherentVector physical sameWires state reference amplitude) =
      Scope.coherentVector physical sameWires
        (fun index => finalLabel layout coefficient modulus environment original (state index))
        reference
        (fun index => (amplitude index * MAC.prefixScalar (oracles := oracles)
          (services := services) (under coefficient (width + 1)) (under modulus (width + 1))
          prepared (width + 1) le_rfl) *
          MAC.prefixScalar (oracles := oracles) (services := services)
            (NativePower.wordRead (Row.weightCell (preparedCtx ctx (width + 1)) (width + 1)))
            (Row.underWeight (under modulus (width + 1)) (width + 1))
            (Negative.prepared (Native.decisionRead (inverseCell ctx (width + 1)))
              (under modulus (width + 1)) prepared) (width + 1) le_rfl) := by
  dsimp only
  intro outcome
  rw [prepared_positive_operator]
  have actual := Clean.clean_positive_action (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires)
    (under coefficient (width + 1)) (Native.decisionRead (inverseCell ctx (width + 1)))
    (under modulus (width + 1)) environment
    (produced coefficient modulus environment original).1.1
    (by rw [produced_read]; exact positive) (by rw [produced_read]; exact fitted)
    (produced coefficient modulus environment original).1.2 outcome.2
  simp only [produced_read] at actual
  exact actual

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
