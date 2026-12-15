/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Arithmetic

/-!
# Complete quantum-operand Horner multiplication with a clean target

Every prefix retains the original source, complete caller frame and all
three original clean work bits. Both outer-selector branches are proved on
the entire label before applying the phase-exact actual circuit theorem.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

variable (params : Parameters) (odd : modulus params % 2 = 1)
  {Saved : Type} (saved : BinaryLabelEncoding Saved)
  (multiplier : QuantumMultiplier params saved) (outer : EncodedBit saved)
  (outerMultiplier : ∀ index,
    (operandSavedBit params saved outer).wire ≠
      (operandMultiplierBit params saved (multiplier.ports index)).wire)

private lemma highIndex_value (params : Parameters) (index : Fin (width params)) :
    (highIndex params index).val = (width params) - index.val - 1 := by
  change (width params) - (index.val + 1) = (width params) - index.val - 1
  omega

private lemma first_prefix_double (params : Parameters) (source word : Word params)
    (selected : Bool)
    (index : Fin (width params)) (first : index.val = 0) :
    prefixWord params source word selected index.val =
      Doubling.doubledWord params (prefixWord params source word selected index.val) := by
  rw [first, prefixWord_zero params, doubledWord_zero params]

/-- A complete actual round advances the prefix and restores every other original field. -/
lemma cleanRound_canonical (source : Word params) (sourceCanonical : Canonical params source)
    (retained : Saved) (index : Fin (width params)) :
    cleanRoundStep params odd saved multiplier outer outerMultiplier index
        ((((source, prefixWord params source (multiplier.value source retained)
          (outer.get retained) index.val), false), (false, false)), retained) =
      ((((source, prefixWord params source (multiplier.value source retained)
        (outer.get retained) (index.val + 1)), false), (false, false)), retained) := by
  let word := multiplier.value source retained
  let selected := outer.get retained
  let target := prefixWord params source word selected index.val
  let stage := stepList (stageGates params saved (multiplier.ports (highIndex params index)) outer
    (outerMultiplier (highIndex params index)))
  have targetCanonical : Canonical params target :=
    prefixWord_canonical params source word selected _
  have bitRead : operandMultiplierValue params saved (multiplier.ports (highIndex params index))
      source retained = word.val.testBit ((width params) - index.val - 1) :=
    (multiplier.reads source retained (highIndex params index)).trans
      (congrArg (fun position => word.val.testBit position) (highIndex_value params index))
  have body := stage_clean_canonical params saved (multiplier.ports (highIndex params index)) outer
    (outerMultiplier (highIndex params index)) source (Doubling.doubledWord params target)
    sourceCanonical (Doubling.doubledWord_canonical params target) retained
  have targetOutput :
      (if selected && operandMultiplierValue params saved
          (multiplier.ports (highIndex params index))
          source retained then modularSumWord params source (Doubling.doubledWord params target)
        else Doubling.doubledWord params target) =
      prefixWord params source word selected (index.val + 1) := by
    rw [bitRead]
    exact (prefixWord_succ params source word selected index.val).symm
  have afterBody : stage ((((source, Doubling.doubledWord params target), false),
      (false, false)), retained) =
      ((((source, prefixWord params source word selected (index.val + 1)), false),
        (false, false)), retained) :=
    body.trans (congrArg (fun result : Word params =>
      ((((source, result), false), (false, false)), retained)) targetOutput)
  by_cases first : index.val = 0
  · have before : target = Doubling.doubledWord params target :=
      first_prefix_double params source word selected index first
    have shifted := congrArg (fun result : Word params =>
      stage ((((source, result), false), (false, false)), retained)) before
    exact (show cleanRoundStep params odd saved multiplier outer outerMultiplier index
        ((((source, target), false), (false, false)), retained) =
          stage ((((source, target), false), (false, false)), retained) from
      ite_eq_left first).trans (shifted.trans afterBody)
  · have doubled := operandDoubling_clean_canonical params odd saved source target targetCanonical
      false false retained
    exact (show cleanRoundStep params odd saved multiplier outer outerMultiplier index
        ((((source, target), false), (false, false)), retained) =
          stage (stepList (operandDoublingGates params odd saved)
            ((((source, target), false), (false, false)), retained)) from
      ite_eq_right first).trans ((congrArg stage doubled).trans afterBody)

/-- Every actual schedule prefix has the original complete clean-frame invariant. -/
lemma cleanPrefix_canonical (source : Word params) (sourceCanonical : Canonical params source)
    (retained : Saved) (processed : Nat) (within : processed ≤ (width params)) :
    UnitaryCircuit.Realizes.stepList
        ((List.ofFn (cleanRoundStep params odd saved multiplier outer outerMultiplier)).take
          processed)
        ((((source, zeroWord params), false), (false, false)), retained) =
      ((((source, prefixWord params source (multiplier.value source retained)
        (outer.get retained) processed), false), (false, false)), retained) := by
  induction processed with
  | zero =>
      exact (congrArg (fun result : Word params =>
        ((((source, result), false), (false, false)), retained))
          (prefixWord_zero params source (multiplier.value source retained)
            (outer.get retained))).symm
  | succ processed ih =>
      let steps := List.ofFn (cleanRoundStep params odd saved multiplier outer outerMultiplier)
      have inBounds : processed < (width params) := by omega
      have listBound : processed < steps.length := by
        simpa only [steps, List.length_ofFn] using inBounds
      have previous := ih (by omega)
      have selected : steps.get ⟨processed, listBound⟩ =
          cleanRoundStep params odd saved multiplier outer outerMultiplier
            ⟨processed, inBounds⟩ := by
        simp only [steps, List.get_ofFn, Fin.cast_mk]
      have actual := UnitaryCircuit.Realizes.stepList_take_succ steps processed listBound
        ((((source, zeroWord params), false), (false, false)), retained)
      exact actual.trans ((congrArg (steps.get ⟨processed, listBound⟩) previous).trans
        ((congrFun selected _).trans
          (cleanRound_canonical params odd saved multiplier outer outerMultiplier source
            sourceCanonical retained ⟨processed, inBounds⟩)))

/-- The complete native program multiplies into the original zero target, retaining all else. -/
lemma clean_canonical (source : Word params) (sourceCanonical : Canonical params source)
    (retained : Saved) :
    cleanStep params odd saved multiplier outer outerMultiplier
        ((((source, zeroWord params), false), (false, false)), retained) =
      ((((source, prefixWord params source (multiplier.value source retained)
        (outer.get retained) (width params)), false), (false, false)), retained) := by
  have actual := cleanPrefix_canonical params odd saved multiplier outer outerMultiplier source
    sourceCanonical retained (width params) le_rfl
  have complete :
      (List.ofFn (cleanRoundStep params odd saved multiplier outer outerMultiplier)).take
          (width params) =
      List.ofFn (cleanRoundStep params odd saved multiplier outer outerMultiplier) :=
    List.take_of_length_le (by simp only [List.length_ofFn, le_refl])
  exact (congrArg (fun steps => UnitaryCircuit.Realizes.stepList steps
      ((((source, zeroWord params), false), (false, false)), retained)) complete).symm.trans actual

/-- The actual complete native tree has the exact clean multiplication action on basis kets. -/
lemma cleanProgram_canonical (environment : OracleModel.empty.Interpretation)
    (source : Word params) (sourceCanonical : Canonical params source) (retained : Saved) :
    (cleanProgram params odd saved multiplier outer outerMultiplier).applyNormalized environment
        (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
          ((operandEncoding params saved).encode
            ((((source, zeroWord params), false), (false, false)), retained)))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((operandEncoding params saved).encode
          ((((source, prefixWord params source (multiplier.value source retained)
            (outer.get retained) (width params)), false), (false, false)), retained))) :=
  ((clean_realizes params odd saved multiplier outer outerMultiplier environment).apply_encoded_ket
    _).trans
    (congrArg (fun state => NormalizedVector.ket
      ((QubitLayout.canonical _).basisEquiv.symm ((operandEncoding params saved).encode state)))
        (clean_canonical params odd saved multiplier outer outerMultiplier source sourceCanonical
          retained))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
