/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Label
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Setter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate

/-!
# The complete third-query label at its independent modular sum

The same ordinary query adds its selected original table word to X and
retains the returned division word in Y. All other physical coordinates,
including flags, the full address and the extra suffix, remain identical.
The same finite word determines the X input to the square and the
bounded output on either digit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
  (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
  (table : Bool → Fin (Nat.pow 2 (Nat.add highRemaining lowWidth)) → Fin (Nat.pow 2 capacity))
  (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
  (input numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls) (address : Address)

/-- The live third query adds the selected word modulo p; an inactive digit retains X. -/
def thirdResultWord : Fin (Nat.pow 2 capacity) :=
  let original := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
    input numerator flags address
  if Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded original then
    ⟨((Query.selectedWord stream highRemaining lowWidth bounded table original).val + input.val) %
      Arithmetic.Sparse.modulus params,
      (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)).trans
        ((Arithmetic.Sparse.modulus_lt_capacity params).trans_le
          (Nat.pow_le_pow_right (by decide) within))⟩
  else input

/-- Both true arithmetic branches preserve the canonical X domain. -/
lemma thirdResultWord_lt (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params)) :
    (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
      input numerator flags address).val < Arithmetic.Sparse.modulus params := by
  unfold thirdResultWord
  dsimp only
  split_ifs
  · exact Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)
  · exact inputBound

/-- A finite canonical result is determined by the exact same modular sum of its reads. -/
private lemma word_eq_of_modular_sum {bound : Nat} (modulus : Nat)
    (actual initial selected input value : Fin bound)
    (read : initial = input)
    (numeric : actual.val = (selected.val + initial.val) % modulus)
    (computed : value.val = (selected.val + input.val) % modulus) : actual = value := by
  subst initial
  exact Fin.ext (numeric.trans computed.symm)

/-- The real third query writes its observed target and preserves the complete Raw remainder. -/
private lemma thirdStages_write_target (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (original : Raw capacity) (value : Fin (Nat.pow 2 capacity))
    (word : Frame.work2 (capacity := capacity)
      (queryStages params (capacity := capacity) within stream highRemaining lowWidth
        bounded fits table
        2 original).2.1.1 = value) :
    (queryStages params (capacity := capacity) within stream highRemaining lowWidth
      bounded fits table 2 original).2.2 =
      resultSetConstant (resultWord (Nat.le_refl capacity) .work2) value original := by
  change resultSetConstant (resultWord (Nat.le_refl capacity) .work2)
    (Frame.work2 (capacity := capacity)
      (queryStages params (capacity := capacity) within stream highRemaining lowWidth
        bounded fits table
        2 original).2.1.1) original = _
  exact congrArg (fun result =>
    resultSetConstant (resultWord (Nat.le_refl capacity) .work2) result original) word

/-- The independent active result has the selected word's modular sum at the original seed. -/
private lemma thirdResultWord_active_value :
    let original : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin input numerator flags address
    Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded original = true →
      (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
        input numerator flags address).val =
      ((Query.selectedWord stream highRemaining lowWidth bounded table original).val + input.val) %
        Arithmetic.Sparse.modulus params := by
  intro original active
  unfold thirdResultWord
  dsimp only
  rw [ite_eq_left active]

private def ThirdStagesActiveWord (fits : Nat.le (Nat.pow 2 lowWidth) capacity) : Prop :=
  let original : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
    seedWithin input numerator flags address
  let after : Raw capacity := (queryStages params (capacity := capacity) within stream highRemaining
    lowWidth bounded fits table 2 original).2.1
  Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded original = true →
    Frame.work2 (capacity := capacity) after.1 =
      thirdResultWord params within stream highRemaining lowWidth bounded
        table seedWithin input numerator flags address

private lemma thirdStages_active_word (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (canonical : ∀ top row, Nat.lt (table top row).val (Arithmetic.Sparse.modulus params))
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params)) :
    ThirdStagesActiveWord params within stream highRemaining lowWidth bounded
      table seedWithin input numerator flags address fits := by
  unfold ThirdStagesActiveWord
  intro original after active
  have actual := seeded_query_target_numeric params within stream highRemaining lowWidth
    bounded fits table canonical seedWithin input numerator flags address inputBound
    numeratorBound 2 (by decide) active
  have inputRead : Frame.work2 (capacity := capacity) original.1 = input :=
    Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags
  have computed := thirdResultWord_active_value params within stream highRemaining lowWidth
    bounded table seedWithin input numerator flags address active
  exact word_eq_of_modular_sum (Arithmetic.Sparse.modulus params)
    ((QueryColumns.assignment 2).target.value (capacity := capacity) after.1)
    ((QueryColumns.assignment 2).target.value (capacity := capacity) original.1)
    (Query.selectedWord stream highRemaining lowWidth bounded table original) input
    (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
      input numerator flags address) inputRead actual computed

/-- The active third query returns the same complete seed at its modularly updated X. -/
private lemma thirdStages_active_seeded (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (canonical : ∀ top row, Nat.lt (table top row).val (Arithmetic.Sparse.modulus params))
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
    (active : Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address) = true) :
    let original := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    (queryStages params (capacity := capacity) within stream highRemaining lowWidth
      bounded fits table 2 original).2.2 =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
          input numerator flags address) numerator flags address := by
  intro original
  have word := thirdStages_active_word params within stream highRemaining lowWidth bounded
    table seedWithin input numerator flags address fits canonical inputBound numeratorBound active
  let result := thirdResultWord params within stream highRemaining lowWidth bounded
    table seedWithin input numerator flags address
  let suffix : Address × Extra capacity := (address, 0)
  have written := thirdStages_write_target params within stream highRemaining lowWidth bounded
    table fits original result word
  have updated := Inversion.Normal.Readout.seeded_window_setWork2
    (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags result suffix
  exact Eq.trans written updated

/-- The independent inactive arithmetic result is the same complete finite X word. -/
private lemma thirdResultWord_inactive
    (active : Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address) ≠ true) :
    thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
      input numerator flags address = input := by
  unfold thirdResultWord
  dsimp only
  rw [ite_eq_right active]

/-- An inactive third query retains the original complete numerical seed. -/
private lemma thirdStages_inactive_seeded (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (active : Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth) bounded
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address) ≠ true) :
    let original := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    (queryStages params (capacity := capacity) within stream highRemaining lowWidth
      bounded fits table 2 original).2.2 =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
          input numerator flags address) numerator flags address := by
  intro original
  have inactive : Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth)
      bounded original = false := Bool.eq_false_iff.mpr active
  have actual := original_seeded_inactive_body_target params within stream highRemaining
    lowWidth bounded fits table seedWithin input numerator flags address 2 (by decide) inactive
  change (queryStages params (capacity := capacity) within stream highRemaining lowWidth
    bounded fits table 2 original).2.2 = original at actual
  have value := thirdResultWord_inactive params within stream highRemaining lowWidth bounded
    table seedWithin input numerator flags address active
  exact actual.trans (congrArg (fun result : Fin (Nat.pow 2 capacity) =>
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      result numerator flags address) value.symm)

/-- The ordinary third query updates exactly the original complete X word on its seed interface. -/
lemma thirdStages_seeded (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (canonical : ∀ top row, Nat.lt (table top row).val (Arithmetic.Sparse.modulus params))
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params)) :
    let original := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    (queryStages params (capacity := capacity) within stream highRemaining lowWidth
      bounded fits table 2 original).2.2 =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        (thirdResultWord params within stream highRemaining lowWidth bounded table seedWithin
          input numerator flags address) numerator flags address := by
  intro original
  by_cases active : Control.digitEnabled capacity stream (Nat.add highRemaining lowWidth)
      bounded original = true
  · exact thirdStages_active_seeded params within stream highRemaining lowWidth bounded table
      seedWithin input numerator flags address fits canonical inputBound numeratorBound active
  · exact thirdStages_inactive_seeded params within stream highRemaining lowWidth bounded table
      seedWithin input numerator flags address fits active

end

namespace Inputs

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The finite result uses the descriptor's actual stored column and the real native digit. -/
def thirdSquareResultWord (store : Store ctx) (input numerator : Fin (Nat.pow 2 capacity))
    (flags : Frame.Controls) (address : Address) : Fin (Nat.pow 2 capacity) :=
  let thirdX := thirdResultWord params physical.within source.stream source.highRemaining
    source.lowWidth source.bounded (RuntimeTable.storedWordTable (source.parameters 2) store)
    physical.inversionWithin input numerator flags address
  SubtractSquare.resultWord physical thirdX numerator
    (Control.digitEnabled capacity physical.stream physical.width physical.widthBound
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
        thirdX numerator flags address))

/-- Both actual digit sectors preserve the original complete canonical X domain. -/
lemma input_thirdSquareResultWord_lt (store : Store ctx)
    (input numerator : Fin (Nat.pow 2 capacity))
    (flags : Frame.Controls) (address : Address)
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params)) :
    (thirdSquareResultWord physical source store input numerator flags address).val <
      Arithmetic.Sparse.modulus params :=
  SubtractSquare.sparse_square_resultWord_lt physical _ _ _
    (thirdResultWord_lt params physical.within source.stream source.highRemaining source.lowWidth
      source.bounded (RuntimeTable.storedWordTable (source.parameters 2) store)
      physical.inversionWithin input numerator flags address inputBound)

end
end Inputs

end Query.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
