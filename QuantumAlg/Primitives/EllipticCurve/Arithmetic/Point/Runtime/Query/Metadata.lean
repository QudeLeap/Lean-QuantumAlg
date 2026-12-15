/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Modulus
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Preservation

/-!
# Complete selector metadata through the ordinary runtime query body

The actual ordinary body restores the full scan pool, all three original point
controls, the complete query address and the extra selector word. Both physical
enable operations are included. These identities hold for arbitrary payload and
workspace values, independently of arithmetic initialization or operand bounds.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit

private abbrev Metadata (w : Nat) :=
  MAU.Inversion.SharedEEA.Scanned.Pool (w + 1) ×
    (Frame.Controls × (Window.Address × Window.Extra (w + 1)))

private def metadata {w : Nat} (state : RuntimeBank.Prefix w) : Metadata w :=
  (state.2.1.1.1.2, (state.2.1.2, state.2.2))

private def streamMetadata {w : Nat} (stream : Fin 2) (value : Metadata w) : Metadata w :=
  if stream.val = 0 then value
  else (value.1, ((value.2.1.2.2, (value.2.1.2.1, value.2.1.1)), value.2.2))

private lemma streamMetadata_twice {w : Nat} (stream : Fin 2) (value : Metadata w) :
    streamMetadata stream (streamMetadata stream value) = value := by
  unfold streamMetadata
  split_ifs <;> rfl

private lemma stream_metadata (w : Nat) (stream : Fin 2) (state : RuntimeBank.Prefix w) :
    metadata ((streamPlacement w stream).grouping state) =
      streamMetadata stream (metadata state) := by
  rw [streamPlacement_grouping, Window.streamPlacement_grouping]
  unfold streamMetadata
  split_ifs <;> rfl

private lemma stream_symm_metadata (w : Nat) (stream : Fin 2) (state : RuntimeBank.Prefix w) :
    metadata ((streamPlacement w stream).grouping.symm state) =
      streamMetadata stream (metadata state) := by
  have actual := stream_metadata w stream ((streamPlacement w stream).grouping.symm state)
  rw [Equiv.apply_symm_apply] at actual
  have transported := congrArg (streamMetadata stream) actual
  rw [streamMetadata_twice] at transported
  exact transported.symm

private lemma addition_metadata (w : Nat) (ports : PortAssignment)
    (state : RuntimeBank.Prefix w) :
    metadata (RuntimeAddition.windowStep w ports state) = metadata state :=
  Prod.ext (RuntimeAddition.windowStep_scanPool w ports state)
    (Prod.ext (RuntimeAddition.windowStep_pointControls w ports state)
      (RuntimeAddition.windowStep_suffix w ports state))

private lemma ordinaryStep_metadata (w : Nat) (stream : Fin 2) (occurrence : Fin 6)
    (state : RuntimeBank.Prefix w) :
    metadata (ordinaryStep w stream occurrence state) = metadata state := by
  change metadata ((streamPlacement w stream).grouping.symm
    (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence)
      ((streamPlacement w stream).grouping state))) = _
  rw [stream_symm_metadata, addition_metadata, stream_metadata, streamMetadata_twice]

private def enabled {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  (state.1, Window.Enable.step (w + 1) stream width bounded state.2)

private lemma digit_metadata_congr {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (first second : RuntimeBank.Prefix w)
    (same : metadata first = metadata second) (index : Fin (width + 1)) :
    (Window.digitBit (w + 1) stream width bounded index).get first.2 =
      (Window.digitBit (w + 1) stream width bounded index).get second.2 := by
  rcases first with
    ⟨firstWorkspace, ⟨⟨⟨⟨firstRegisters, firstPool⟩, firstNumerator⟩, firstFlags⟩, firstSuffix⟩⟩
  rcases second with
    ⟨secondWorkspace, ⟨⟨⟨⟨secondRegisters, secondPool⟩, secondNumerator⟩, secondFlags⟩,
      secondSuffix⟩⟩
  have flags := congrArg (fun value : Metadata w => value.2.1) same
  have suffix := congrArg (fun value : Metadata w => value.2.2) same
  cases flags
  cases suffix
  refine Fin.cases ?_ (fun address => ?_) index
  · change (Window.streamBit (w + 1) stream).get _ =
      (Window.streamBit (w + 1) stream).get _
    unfold Window.streamBit
    split_ifs <;> rfl
  · rfl

private lemma poolFlip_metadata_congr {w : Nat} (index : Fin 15)
    (first second : RuntimeBank.Prefix w) (same : metadata first = metadata second) :
    metadata (first.1, (Window.poolPrefixBit (w + 1) index).flip first.2) =
      metadata (second.1, (Window.poolPrefixBit (w + 1) index).flip second.2) := by
  rcases first with
    ⟨firstWorkspace, ⟨⟨⟨⟨firstRegisters, firstPool⟩, firstNumerator⟩, firstFlags⟩, firstSuffix⟩⟩
  rcases second with
    ⟨secondWorkspace, ⟨⟨⟨⟨secondRegisters, secondPool⟩, secondNumerator⟩, secondFlags⟩,
      secondSuffix⟩⟩
  have pools := congrArg (fun value : Metadata w => value.1) same
  have flags := congrArg (fun value : Metadata w => value.2.1) same
  have suffix := congrArg (fun value : Metadata w => value.2.2) same
  cases pools
  cases flags
  cases suffix
  unfold Window.poolPrefixBit
  split
  · unfold Window.existingPoolBit
    split <;> rfl
  · rfl

private lemma enabled_metadata_congr {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (first second : RuntimeBank.Prefix w)
    (same : metadata first = metadata second) :
    metadata (enabled stream width bounded first) =
      metadata (enabled stream width bounded second) := by
  have readings := digit_metadata_congr stream width bounded first second same
  have flipped := poolFlip_metadata_congr ⟨1, by decide⟩ first second same
  have zeros :
      (∀ index, (Window.digitBit (w + 1) stream width bounded index).get first.2 = false) =
      (∀ index, (Window.digitBit (w + 1) stream width bounded index).get second.2 = false) := by
    apply propext
    constructor
    · intro zero index
      rw [← readings index]
      exact zero index
    · intro zero index
      rw [readings index]
      exact zero index
  change metadata (first.1,
    if ∀ index, (Window.digitBit (w + 1) stream width bounded index).get first.2 = false
      then first.2 else (Window.Enable.outputBit (w + 1)).flip first.2) =
    metadata (second.1,
      if ∀ index, (Window.digitBit (w + 1) stream width bounded index).get second.2 = false
        then second.2 else (Window.Enable.outputBit (w + 1)).flip second.2)
  by_cases zero : ∀ index,
      (Window.digitBit (w + 1) stream width bounded index).get second.2 = false
  · have firstZero := Eq.mpr zeros zero
    simp only [ite_eq_left firstZero, ite_eq_left zero]
    exact same
  · have firstNonzero : ¬∀ index,
        (Window.digitBit (w + 1) stream width bounded index).get first.2 = false :=
      fun firstZero => zero (Eq.mp zeros firstZero)
    simp only [ite_eq_right firstNonzero, ite_eq_right zero]
    exact flipped

private lemma placed_ordinary (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) (state : RuntimeBank.Prefix w) :
    placedPointStep w positive stream occurrence state =
      ordinaryStep w stream occurrence state := by
  unfold placedPointStep pointStep
  rw [ite_eq_right ordinary]
  rfl

private lemma ordinaryBody_metadata (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) :
    metadata (runtimeQueryBodyStep w positive stream width bounded occurrence state) =
      metadata state := by
  change metadata (enabled stream width bounded
    (placedPointStep w positive stream occurrence (enabled stream width bounded state))) = _
  rw [placed_ordinary w positive stream occurrence ordinary]
  have actual := enabled_metadata_congr stream width bounded
    (ordinaryStep w stream occurrence (enabled stream width bounded state))
    (enabled stream width bounded state)
    (ordinaryStep_metadata w stream occurrence (enabled stream width bounded state))
  refine actual.trans ?_
  unfold enabled
  rw [Window.Enable.step_step]

/-- The complete original scan pool is restored through the real two-enable ordinary body. -/
lemma ordinaryBodyStep_scanPool (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) :
    (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1.1.1.2 =
      state.2.1.1.1.2 :=
  congrArg (fun value : Metadata w => value.1)
    (ordinaryBody_metadata w positive stream width bounded occurrence ordinary state)

/-- The complete original C/N/W tuple survives every ordinary body input. -/
lemma ordinaryBodyStep_pointControls (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) :
    (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1.2 = state.2.1.2 :=
  congrArg (fun value : Metadata w => value.2.1)
    (ordinaryBody_metadata w positive stream width bounded occurrence ordinary state)

/-- The complete address and every original extra selector bit retain their joint value. -/
lemma ordinaryBodyStep_suffix (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) :
    (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.2 = state.2.2 :=
  congrArg (fun value : Metadata w => value.2.2)
    (ordinaryBody_metadata w positive stream width bounded occurrence ordinary state)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
