/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Semantics
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Complete caller records of the stored-modulus coefficient

The arithmetic program still receives only actual typed source references.
The mathematical specification selects a semantic record and interprets its
result when the original stored modulus represents that specification.
No canonical input or coprimality premise is needed for the total coefficient.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Actual full-path semantic record; the specification is absent from the program syntax. -/
def coefficientIntoWordStep (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (coefficientIntoWord (model := model) denominator modulus output).Path :=
  Classical.choose (coefficientIntoWord_actualRecord (environment := environment) spec
    denominator modulus output)

/-- Arbitrary reference blocks, hidden state and prior history follow the actual record. -/
lemma coefficientIntoWord_execute (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (coefficientIntoWord (model := model) denominator modulus output).execute environment
      Reference state = state.mapClassical (fun entry =>
        let result := coefficientIntoWordStep (environment := environment) spec
          denominator modulus output (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  (Classical.choose_spec (coefficientIntoWord_actualRecord (environment := environment) spec
    denominator modulus output)).1 Reference state

/-- Lexical scratch is absent from every returned caller read outside the one result. -/
lemma coefficientIntoWordStep_read_other (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (hidden : model.HiddenState) {shape : CShape} (other : CInputRef ctx shape)
    (separate : output.key ∉ other.storageKeys) :
    (coefficientIntoWordStep (environment := environment) spec denominator modulus output
      (store, hidden)).1.1.read other = store.read other :=
  ((Classical.choose_spec (coefficientIntoWord_actualRecord (environment := environment) spec
    denominator modulus output)).2 (store, hidden)).1 other separate

private lemma word_eq {bits : Nat} (first second : CShape.Word bits)
    (same : first.toNat = second.toNat) : first = second := by
  cases first with
  | unsignedWord first =>
    cases second with
    | unsignedWord second => exact congrArg CShape.Value.unsignedWord (Fin.ext same)

/-- A genuine stored modulus yields exactly one caller write, including operand aliases. -/
lemma coefficientIntoWordStep_store (spec : ModulusSpec width)
    (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (hidden : model.HiddenState) (represents : (store.read modulus).toNat = spec.modulus) :
    (coefficientIntoWordStep (environment := environment) spec denominator modulus output
      (store, hidden)).1.1 = store.write output
      (CShape.wordOfNat width (coefficientResidue spec (store.read denominator)).val) := by
  apply Store.store_eq_write_of_read_frame
  · apply word_eq
    have fitted : (coefficientResidue spec (store.read denominator)).val < 2 ^ width :=
      lt_of_lt_of_le (coefficientResidue spec (store.read denominator)).isLt spec.le_capacity
    exact (((Classical.choose_spec (coefficientIntoWord_actualRecord
      (environment := environment) spec denominator modulus output)).2
        (store, hidden)).2 represents).trans (Nat.mod_eq_of_lt fitted).symm
  · intro shape input separate
    exact coefficientIntoWordStep_read_other spec denominator modulus output store hidden
      (.storage input) (by simpa [CInputRef.storageKeys] using separate)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
