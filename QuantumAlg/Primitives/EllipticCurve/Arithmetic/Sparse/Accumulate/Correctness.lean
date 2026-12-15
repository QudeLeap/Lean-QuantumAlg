/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Arithmetic

/-!
# Actual arbitrary-accumulator multiplication and complete source restoration

The original target ranges over all canonical residues, including nonzero
accumulators. Every forward prefix retains the original multiplier, outer
selector, caller complement and clean flags. The actual complete inverse
then restores the source for both outer-selector branches.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate

noncomputable section

open QuantumAlg.EncodedBit GateSpec Horner ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : (RetainedMultiplier params) saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    ((operandSavedBit params) saved outer).wire ≠
      ((operandMultiplierBit params) saved (.retained (multiplier.bits index))).wire)

/-- The complete actual next add uses the unchanged original multiplier bit. -/
lemma forwardRound_canonical (source target : (Word params)) (sourceCanonical : (Canonical
    params) source)
    (retained : Saved) (index : Fin (width params)) :
    (forwardRoundStep params odd) saved multiplier outer outerMultiplier index
        (((((sourceWord params) source (index.val - 1),
          (accumulatorWord params) source (multiplier.value retained) target
            (outer.get retained) index.val), false), (false, false)), retained) =
      (((((sourceWord params) source index.val,
        (accumulatorWord params) source (multiplier.value retained) target
          (outer.get retained) (index.val + 1)), false), (false, false)), retained) := by
  let word := multiplier.value retained
  let selected := outer.get retained
  let previous := (sourceWord params) source (index.val - 1)
  let current := (sourceWord params) source index.val
  let accumulator := (accumulatorWord params) source word target selected index.val
  let stage := stepList ((stageGates params) saved (.retained (multiplier.bits index)) outer
    (outerMultiplier index))
  have accumulatorCanonical : (Canonical params) accumulator :=
    (accumulatorWord_canonical params) source word target selected index.val
  have body := (stage_clean_canonical params) saved (.retained (multiplier.bits index)) outer
    (outerMultiplier index) current accumulator
    ((sourceWord_canonical params) source sourceCanonical index.val) accumulatorCanonical retained
  have bitRead : (operandMultiplierValue params) saved (.retained (multiplier.bits index)) current
      retained = word.val.testBit index.val := multiplier.reads retained index
  have targetOutput :
      (if selected && (operandMultiplierValue params) saved (.retained (multiplier.bits index))
          current retained then (modularSumWord params) current accumulator else accumulator) =
      (accumulatorWord params) source word target selected (index.val + 1) := by
    rw [bitRead]
    exact ((accumulatorWord_succ params) source word target selected sourceCanonical index.val).symm
  have afterBody : stage ((((current, accumulator), false), (false, false)), retained) =
      ((((current, (accumulatorWord params) source word target selected (index.val + 1)), false),
        (false, false)), retained) :=
    body.trans (congrArg (fun result : (Word params) =>
      ((((current, result), false), (false, false)), retained)) targetOutput)
  by_cases first : index.val = 0
  · have unchanged : previous = current := by dsimp only [previous, current]; rw [first]
    have shifted := congrArg (fun value : (Word params) =>
      stage ((((value, accumulator), false), (false, false)), retained)) unchanged
    exact (show (forwardRoundStep params odd) saved multiplier outer outerMultiplier index
        ((((previous, accumulator), false), (false, false)), retained) =
          stage ((((previous, accumulator), false), (false, false)), retained) from
      ite_eq_left first).trans (shifted.trans afterBody)
  · have indexNext : index.val - 1 + 1 = index.val := by omega
    have currentEq : (Doubling.doubledWord params) previous = current :=
      congrArg ((sourceWord params) source) indexNext
    have doubled := (sourceDoubling_canonical params odd) saved previous accumulator
      ((sourceWord_canonical params) source sourceCanonical _) false false retained
    have prepared := doubled.trans (congrArg (fun value : (Word params) =>
      ((((value, accumulator), false), (false, false)), retained)) currentEq)
    exact (show (forwardRoundStep params odd) saved multiplier outer outerMultiplier index
        ((((previous, accumulator), false), (false, false)), retained) =
          stage ((sourceDoublingStep params odd) saved
            ((((previous, accumulator), false), (false, false)), retained)) from
      ite_eq_right first).trans ((congrArg stage prepared).trans afterBody)

/-- Every executed low-bit prefix has the complete original-frame invariant. -/
lemma forwardPrefix_canonical (source target : (Word params)) (sourceCanonical : (Canonical
    params) source)
    (targetCanonical : (Canonical params) target) (retained : Saved)
    (processed : Nat) (within : processed ≤ (width params)) :
    UnitaryCircuit.Realizes.stepList
        ((List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)).take
            processed)
        ((((source, target), false), (false, false)), retained) =
      (((((sourceWord params) source (processed - 1),
        (accumulatorWord params) source (multiplier.value retained) target (outer.get retained)
            processed),
          false), (false, false)), retained) := by
  induction processed with
  | zero =>
      exact (congrArg (fun result : (Word params) =>
        ((((source, result), false), (false, false)), retained))
          ((accumulatorWord_zero params) source (multiplier.value retained) target
            (outer.get retained) targetCanonical)).symm
  | succ processed ih =>
      let steps := List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)
      have inBounds : processed < (width params) := by omega
      have listBound : processed < steps.length := by
        simpa only [steps, List.length_ofFn] using inBounds
      have previous := ih (by omega)
      have selected : steps.get ⟨processed, listBound⟩ =
          (forwardRoundStep params odd) saved multiplier outer outerMultiplier ⟨processed,
              inBounds⟩ := by
        simp only [steps, List.get_ofFn, Fin.cast_mk]
      have actual := UnitaryCircuit.Realizes.stepList_take_succ steps processed listBound
        ((((source, target), false), (false, false)), retained)
      exact actual.trans ((congrArg (steps.get ⟨processed, listBound⟩) previous).trans
        ((congrFun selected _).trans
          ((forwardRound_canonical params odd) saved multiplier outer outerMultiplier source target
            sourceCanonical retained ⟨processed, inBounds⟩)))

lemma forward_canonical (source target : (Word params)) (sourceCanonical : (Canonical params)
    source)
    (targetCanonical : (Canonical params) target) (retained : Saved) :
    (forwardStep params odd) saved multiplier outer outerMultiplier
        ((((source, target), false), (false, false)), retained) =
      (((((sourceWord params) source ((width params) - 1),
        (accumulatorWord params) source (multiplier.value retained) target (outer.get retained)
            (width params)),
          false), (false, false)), retained) := by
  have actual := (forwardPrefix_canonical params odd) saved multiplier outer outerMultiplier
      source target
    sourceCanonical targetCanonical retained (width params) le_rfl
  have complete :
      (List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier)).take
          (width params) =
        List.ofFn ((forwardRoundStep params odd) saved multiplier outer outerMultiplier) :=
    List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
  exact (congrArg (fun steps => UnitaryCircuit.Realizes.stepList steps
      ((((source, target), false), (false, false)), retained)) complete).symm.trans actual

/-- Every actual source inverse is executed; the current accumulator may be any word. -/
lemma restoration_canonical (source target : (Word params)) (canonical : (Canonical params) source)
    (retained : Saved) (count : Nat) :
    ((inverseSourceDoublingStep params odd) saved)^[count]
        (((((sourceWord params) source count, target), false), (false, false)), retained) =
      ((((source, target), false), (false, false)), retained) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have first := (inverseSourceDoubling_restore params odd) saved ((sourceWord params) source
          count) target
        ((sourceWord_canonical params) source canonical count) false false retained
      have actual := Function.iterate_succ_apply ((inverseSourceDoublingStep params odd) saved)
          count
        (((((sourceWord params) source (count + 1), target), false), (false, false)), retained)
      exact actual.trans
        ((congrArg (((inverseSourceDoublingStep params odd) saved)^[count]) first).trans ih)

/-- The arbitrary original canonical accumulator receives the selected product;
all original source, multiplier, caller and work fields are restored. -/
lemma fullStep_canonical (source target : (Word params)) (sourceCanonical : (Canonical params)
    source)
    (targetCanonical : (Canonical params) target) (retained : Saved) :
    (fullStep params odd) saved multiplier outer outerMultiplier
        ((((source, target), false), (false, false)), retained) =
      ((((source, (accumulatedWord params) source (multiplier.value retained) target
        (outer.get retained)), false), (false, false)), retained) :=
  (congrArg (((inverseSourceDoublingStep params odd) saved)^[(width params) - 1])
    ((forward_canonical params odd) saved multiplier outer outerMultiplier source target
        sourceCanonical
      targetCanonical retained)).trans
    (((restoration_canonical params odd) saved source _ sourceCanonical retained ((width params)
        - 1)).trans
      (congrArg (fun result : (Word params) => ((((source, result), false), (false, false)),
          retained))
        ((accumulatorWord_full params) source (multiplier.value retained) target (outer.get
            retained)
          targetCanonical)))

/-- Literal actual native execution implements arbitrary-accumulator MAC without phase loss. -/
lemma program_canonical (environment : OracleModel.empty.Interpretation) (source target : (Word
    params))
    (sourceCanonical : (Canonical params) source) (targetCanonical : (Canonical params) target)
        (retained : Saved) :
    ((program params odd) saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          (((operandEncoding params) saved).encode
            ((((source, target), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        (((operandEncoding params) saved).encode
          ((((source, (accumulatedWord params) source (multiplier.value retained) target
            (outer.get retained)), false), (false, false)), retained))) :=
  (((realizes params odd) saved multiplier outer outerMultiplier environment).apply_encoded_ket
      _).trans
    (congrArg (fun state => NormalizedVector.ket
      ((QubitLayout.canonical _).basisEquiv.symm (((operandEncoding params) saved).encode state)))
        ((fullStep_canonical params odd) saved multiplier outer outerMultiplier source target
            sourceCanonical
          targetCanonical retained))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate
