/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Hadamard
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed

/-! # The same chosen physical digit preserves the original flag and address data across Point -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup

noncomputable section

private def digitFieldsFlip (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) (fields : Frame.Controls × Address) : Frame.Controls × Address :=
  Fin.cases
    (if stream.val = 0 then ((!fields.1.1, fields.1.2), fields.2)
      else ((fields.1.1, (fields.1.2.1, !fields.1.2.2)), fields.2))
    (fun address => (fields.1, (finIdentityBit 15
      ⟨address.val, address.isLt.trans_le bounded⟩).flip fields.2))
    index

private lemma digitFieldsFlip_normal (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) (fields : Frame.Controls × Address) :
    (digitFieldsFlip stream width bounded index fields).1.2.1 = fields.1.2.1 := by
  refine Fin.cases ?_ (fun _ => rfl) index
  simp only [digitFieldsFlip, Fin.cases_zero]
  split <;> rfl

private lemma flip_seed_control (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (suffix : Extra capacity) :
    (pointBit capacity (Frame.pointControlBit capacity)).flip
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
        (address, suffix)) =
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (!flags.1, flags.2), (address, suffix)) :=
  congrArg (fun point : Frame.Raw capacity => (point, (address, suffix)))
    (Inversion.Normal.Readout.seeded_retainedFlag_flip modulus capacity within input numerator
      flags (prodLeftBit .bool (.prod .bool .bool) boolBit))

private lemma flip_seed_work (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (address : Address) (suffix : Extra capacity) :
    (pointBit capacity (Frame.workBit capacity)).flip
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator flags,
        (address, suffix)) =
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator
        (flags.1, (flags.2.1, !flags.2.2)), (address, suffix)) :=
  congrArg (fun point : Frame.Raw capacity => (point, (address, suffix)))
    (Inversion.Normal.Readout.seeded_retainedFlag_flip modulus capacity within input numerator
      flags (prodRightBit .bool (.prod .bool .bool) (prodRightBit .bool .bool boolBit)))

private lemma digit_flip_seed_fields (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (suffix : Extra capacity)
    (index : Fin (width + 1)) (fields : Frame.Controls × Address) :
    let next := digitFieldsFlip stream width bounded index fields
    ((Enable.layout capacity stream width bounded).source.bit index).flip
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator fields.1,
        (fields.2, suffix)) =
      (Inversion.Normal.Readout.seeded modulus capacity within input numerator next.1,
        (next.2, suffix)) := by
  refine Fin.cases ?_ (fun _ => rfl) index
  by_cases first : stream.val = 0
  · simp only [digitFieldsFlip, Enable.layout, digitBit, Fin.cases_zero, streamBit,
      ite_eq_left first]
    exact flip_seed_control modulus capacity within input numerator fields.1 fields.2 suffix
  · simp only [digitFieldsFlip, Enable.layout, digitBit, Fin.cases_zero, streamBit,
      ite_eq_right first]
    exact flip_seed_work modulus capacity within input numerator fields.1 fields.2 suffix

private lemma digit_flip_blank_fields (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (input numerator : Fin (2 ^ capacity)) (suffix : Extra capacity)
    (index : Fin (width + 1)) (fields : Frame.Controls × Address) :
    let next := digitFieldsFlip stream width bounded index fields
    ((Enable.layout capacity stream width bounded).source.bit index).flip
      (Seed.blank input numerator fields.1 (fields.2, suffix)) =
      Seed.blank input numerator next.1 (next.2, suffix) := by
  refine Fin.cases ?_ (fun _ => rfl) index
  fin_cases stream <;> rfl

private lemma word_flips_from_fields {Data Fields : Type}
    {labels : BinaryLabelEncoding Data} {width : Nat} (word : Word labels width)
    (encode : Fields → Data) (flipFields : Fin width → Fields → Fields)
    (flip : ∀ index fields, (word.bit index).flip (encode fields) =
      encode (flipFields index fields)) (indices : List (Fin width)) (fields : Fields) :
    Word.xorConstantIndicesStep word indices (encode fields) =
      encode (indices.foldl (fun current index => flipFields index current) fields) := by
  induction indices generalizing fields with
  | nil => rfl
  | cons first tail ih =>
      exact (congrArg (Word.xorConstantIndicesStep word tail) (flip first fields)).trans
        (ih (flipFields first fields))

private lemma field_read_after_flips {Fields Value : Type} {width : Nat}
    (flip : Fin width → Fields → Fields) (read : Fields → Value)
    (preserved : ∀ index fields, read (flip index fields) = read fields)
    (indices : List (Fin width)) (fields : Fields) :
    read (indices.foldl (fun current index => flip index current) fields) = read fields := by
  induction indices generalizing fields with
  | nil => rfl
  | cons first tail ih => exact (ih (flip first fields)).trans (preserved first fields)

private lemma paired_word_set {Data Fields Value : Type}
    {labels : BinaryLabelEncoding Data} {width : Nat} (word : Word labels width)
    (seeded blank : Fields → Data) (flip : Fin width → Fields → Fields)
    (seededFlip : ∀ index fields, (word.bit index).flip (seeded fields) =
      seeded (flip index fields))
    (blankFlip : ∀ index fields, (word.bit index).flip (blank fields) = blank (flip index fields))
    (read : Fields → Value) (preserved : ∀ index fields, read (flip index fields) = read fields)
    (fields : Fields) (digit : Fin (2 ^ width))
    (sameDigit : ∀ index, (word.bit index).get (seeded fields) =
      (word.bit index).get (blank fields)) :
    let move := resultSetConstant word digit
    ∃ after : Fields, move (seeded fields) = seeded after ∧
      move (blank fields) = blank after ∧ read after = read fields := by
  let toggles (raw : Data) : Fin (2 ^ width) :=
    ⟨Nat.ofBits (fun index => (word.bit index).get raw ^^ digit.val.testBit index.val),
      Nat.ofBits_lt_two_pow _⟩
  have identical : toggles (blank fields) = toggles (seeded fields) := by
    apply Fin.ext
    apply congrArg Nat.ofBits
    funext index
    exact congrArg (fun bit => bit ^^ digit.val.testBit index.val) (sameDigit index).symm
  let indices := Word.constantOneIndices (toggles (seeded fields))
  let after := indices.foldl (fun current index => flip index current) fields
  have seedLaw := word_flips_from_fields word seeded flip seededFlip indices fields
  have blankLaw := word_flips_from_fields word blank flip blankFlip indices fields
  have kept := field_read_after_flips flip read preserved indices fields
  refine ⟨after, ?_, ?_, kept⟩
  · change Word.xorConstantStep word (toggles (seeded fields)) (seeded fields) = _
    exact (congrFun (Word.xorConstantStep_eq_indicesStep word (toggles (seeded fields)))
      (seeded fields)).trans seedLaw
  · change Word.xorConstantStep word (toggles (blank fields)) (blank fields) = _
    have chosen := congrArg (fun value => Word.xorConstantStep word value (blank fields))
      identical
    have applied := congrFun (Word.xorConstantStep_eq_indicesStep word (toggles (seeded fields)))
      (blank fields)
    exact chosen.trans (applied.trans blankLaw)

private def digit_set_seed_and_blank (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator nextInput nextNumerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (suffix : Extra capacity)
    (digit : Fin (2 ^ (width + 1))) :=
  let seeded (fields : Frame.Controls × Address) : Raw capacity :=
    (Inversion.Normal.Readout.seeded modulus capacity within input numerator fields.1,
      (fields.2, suffix))
  let blank (fields : Frame.Controls × Address) : Raw capacity :=
    Seed.blank nextInput nextNumerator fields.1 (fields.2, suffix)
  let seedLaw := digit_flip_seed_fields modulus capacity within stream width bounded
    input numerator suffix
  let blankLaw := digit_flip_blank_fields capacity stream width bounded nextInput nextNumerator
    suffix
  let word := (Enable.layout capacity stream width bounded).source
  fun recognized => PLift.up (paired_word_set word seeded blank
    (digitFieldsFlip stream width bounded) seedLaw blankLaw
    (fun fields => fields.1.2.1) (digitFieldsFlip_normal stream width bounded) (flags, address)
    digit recognized)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
