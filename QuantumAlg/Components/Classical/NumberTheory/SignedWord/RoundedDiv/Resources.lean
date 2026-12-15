/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.RoundedDiv.Execution

/-!
# Native resources and live space of signed nearest division

The independent instruction trace records the chosen magnitude, correction and
sign-restoration arms. The real circuit has at most thirteen native instructions
and visits only the caller's original context, including its quantum systems.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.SignedWord.RoundedDiv

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Independent native instruction formula for the three actual stored-sign selections. -/
def bodyTrace (width : Nat) (magnitudeNegative correctionNegative restoreNegative : Bool) :
    List (Resource.Event model) :=
  signTrace (model := model) width ++ magnitudeTrace (model := model) width magnitudeNegative ++
    ([.wordResize width (width + 1), .wordUnary .shiftLeft (width + 1),
      .wordResize width (width + 1), .wordBinary .add (width + 1)] ++
      (if correctionNegative then [.wordUnary .decrement (width + 1)] else []) ++
      [.wordUnary .shiftLeft (width + 1), .divRem (width + 1) (width + 1),
        .wordResize (width + 1) width] ++
      (if restoreNegative then [.wordUnary .complement width,
        .wordUnary .increment width] else []) : List Resource.ClassicalOpLabel).map
      (fun label => .classicalOperation (BitWord.selectedCoordinate (execution := model) label))

/-- Every actual path charges exactly the instructions selected by its three recorded flags. -/
lemma body_events (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path) :
    (body (model := model) refs).eventTrace path = bodyTrace (model := model) width
      (bodyMagnitudeNegative refs path) (bodyCorrectionNegative refs path)
      (bodyRestoreNegative refs path) := by
  rcases path with ⟨⟨normalized, widened⟩, ⟨added, correctionRecord, doubled⟩,
    divided, resized, restoreRecord⟩
  change (SignedWord.normalizeMagnitude (model := model) refs.numerator refs.negative
    refs.magnitude).Path at normalized
  change (((BitWord.instruction (execution := model) (resizeMagnitudeOp refs)).Path ×
    (BitWord.instruction (execution := model) (doubleNumeratorOp refs)).Path) ×
    (BitWord.instruction (execution := model) (resizeDenominatorOp refs)).Path) at widened
  change (BitWord.instruction (execution := model) (divideOp refs)).Path at divided
  cases correctionRecord <;> cases restoreRecord
  all_goals
    rename_i correctionPath restorePath
    dsimp only [correctionChoice, restoreChoice, Circuit.Path] at correctionPath restorePath
  all_goals simp only [body, prepare, widenMagnitude, widenDenominator, roundingArm,
    divide, finish, Circuit.eventTrace, normalizeMagnitude, correctionInto, restoreInto,
    correctionChoice, restoreChoice, BitWord.bitWord_instruction_eventTrace]
  all_goals rw [SignedWord.normalizeMagnitude_events]
  all_goals simp only [bodyTrace, bodyMagnitudeNegative, bodyCorrectionNegative,
    bodyRestoreNegative, SignedWord.selectedNegative, Bool.false_eq_true, ite_false,
    ite_true, ClassicalOp.label, resizeMagnitudeOp, doubleNumeratorOp,
    resizeDenominatorOp, addDenominatorOp, correctNumeratorOp, doubleDenominatorOp,
    divideOp, resizeQuotientOp, complementOutputOp, incrementOutputOp,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil]

/-- The actual store path uses the original numerator's sign in all three native selections. -/
lemma body_actualEvents (refs : BodyRefs ctx width) (separation : Separation refs)
    (store : Store ctx) (widthPositive : 0 < width) :
    (body (model := model) refs).eventTrace (bodyStep (model := model) refs store).2 =
      bodyTrace (model := model) width (rawIsNegative (store.read refs.numerator))
        (rawIsNegative (store.read refs.numerator))
        (rawIsNegative (store.read refs.numerator)) := by
  let prepared := (prepareStep (model := model) refs store).1
  let rounded := (roundingStep (model := model) refs prepared).1
  let divided := rounded.applyOp (divideOp refs)
  have preparedSign : (prepared.read (writeInput refs.negative)).toBool =
      rawIsNegative (store.read refs.numerator) :=
    (prepare_values (model := model) refs separation store widthPositive).2.2
  have roundingSign : ((prepared.applyOp (addDenominatorOp refs)).read
      (writeInput refs.negative)).toBool = rawIsNegative (store.read refs.numerator) := by
    rw [read_other prepared (addDenominatorOp refs) refs.negative
      (Ne.symm separation.negativeNeWideNumerator)]
    exact preparedSign
  have roundedSign : (rounded.read (writeInput refs.negative)).toBool =
      rawIsNegative (store.read refs.numerator) := by
    rw [rounding_callerFrame (model := model) refs prepared (writeInput refs.negative)
      (by simpa only [writeInput, CInputRef.storageKeys, List.mem_singleton] using
        Ne.symm separation.negativeNeWideNumerator)
      (by simpa only [writeInput, CInputRef.storageKeys, List.mem_singleton] using
        Ne.symm separation.negativeNeWideDenominator)]
    exact preparedSign
  have finishSign : ((divided.applyOp (resizeQuotientOp refs)).read
      (writeInput refs.negative)).toBool = rawIsNegative (store.read refs.numerator) := by
    rw [read_other divided (resizeQuotientOp refs) refs.negative
      (Ne.symm separation.negativeNeOutput),
      read_other rounded (divideOp refs) refs.negative (Ne.symm separation.negativeNeDivision)]
    exact roundedSign
  rw [body_events]
  change bodyTrace (model := model) width
    (SignedWord.magnitudeNegative (model := model) refs.numerator (writeInput refs.negative)
      refs.magnitude
      (magnitudeStep (model := model) refs.numerator (writeInput refs.negative) refs.magnitude
        (signStore refs.numerator refs.negative store)).2)
    (SignedWord.selectedNegative (selectCorrectionStep (model := model) refs
      (prepared.applyOp (addDenominatorOp refs))).2)
    (SignedWord.selectedNegative (selectRestoreStep (model := model) refs
      (divided.applyOp (resizeQuotientOp refs))).2) = _
  rw [magnitudeStep_negative, selectCorrectionStep_negative, selectRestoreStep_negative,
    rawWord_classifySign_correct, roundingSign, finishSign]

/-- The actual ordered trace has at most thirteen native instructions on every path. -/
lemma body_eventCount_le (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path) :
    ((body (model := model) refs).eventTrace path).length ≤ 13 := by
  rw [body_events]
  simp only [bodyTrace, signTrace, magnitudeTrace, List.length_append,
    List.length_cons, List.length_nil, List.length_map]
  split <;> split <;> split <;>
    simp only [List.length_cons, List.length_nil] <;> decide

/-- Unit native durations preserve every sequential dependency and total at most thirteen. -/
lemma body_depth_le (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path) :
    (body (model := model) refs).depth (fun _ => 1) path ≤ 13 := by
  have normalizationBound := SignedWord.normalizeMagnitude_depth_le (model := model) refs.numerator
    refs.negative refs.magnitude path.1.1
  rcases path with ⟨⟨normalized, widened⟩, ⟨added, correctionRecord, doubled⟩,
    divided, resized, restoreRecord⟩
  change (SignedWord.normalizeMagnitude (model := model) refs.numerator refs.negative
    refs.magnitude).Path at normalized
  cases correctionRecord <;> cases restoreRecord <;>
    simp only [body, prepare, widenMagnitude, widenDenominator, roundingArm,
      divide, finish, correctionInto, restoreInto, correctionChoice, restoreChoice,
      normalizeMagnitude, Circuit.depth, BitWord.instruction, Circuit.eventDepth,
      DepthExpr.depthEval] at * <;> omega

/-- Every visited context is the original complete caller context. -/
lemma body_visited (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path)
    (visited : RuntimeCtx model.kind) (present : visited ∈ (body (model := model)
      refs).visitedContexts path) :
    visited = ctx := by
  rcases path with ⟨⟨normalized, widened⟩, ⟨added, correctionRecord, doubled⟩,
    divided, resized, restoreRecord⟩
  change (SignedWord.normalizeMagnitude (model := model) refs.numerator refs.negative
    refs.magnitude).Path at normalized
  cases correctionRecord <;> cases restoreRecord <;>
    simp only [body, prepare, widenMagnitude, widenDenominator, roundingArm,
      divide, finish, correctionInto, restoreInto, correctionChoice, restoreChoice,
      Circuit.visitedContexts, normalizeMagnitude, BitWord.instruction] at present <;>
    rw [SignedWord.normalizeMagnitude_visited] at present <;>
    split at present <;>
    simpa only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_self]
      using present

/-- Resident space includes every original classical cell and quantum system. -/
lemma body_resident_le (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path) :
    (body (model := model) refs).peakResidentSpace path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  rw [body_visited refs path visited present]

/-- No auxiliary allocation is added to the caller-supplied scratch and quantum context. -/
lemma body_auxiliary_le (refs : BodyRefs ctx width) (path : (body (model := model) refs).Path) :
    (body (model := model) refs).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  rw [body_visited refs path visited present]

end

end QuantumAlg.ClassicalRoutines.NumberTheory.SignedWord.RoundedDiv
