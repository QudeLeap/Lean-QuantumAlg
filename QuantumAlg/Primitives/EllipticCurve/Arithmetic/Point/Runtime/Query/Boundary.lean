/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Metadata
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Loading
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control

/-!
# Original selector data at the first division boundary

The complete label operations of the two ordinary queries retain the scan pool,
C/N/W, address and every extra selector bit. The subsequent actual enable and
temporary-control preparation therefore read the same original whole digit.
The zero normal bit comes from the same seeded label. None of these identities
requires numerical operand bounds or restricts any high payload bit.

These are complete-label identities for the existing operations. They do not
identify a measured branch operator with its clean-address label action.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private lemma resultWord_xor_metadata (w : Nat) (port : WordPort)
    (value : Fin (2 ^ w)) (state : RuntimeBank.Prefix w) :
    metadata (state.1, Word.xorConstantStep (Window.resultWord (Nat.le_succ w) port)
      value state.2) = metadata state := by
  unfold Word.xorConstantStep
  apply GateSpec.stepList_preserves_of_targetFlipPreserves
    (project := fun label => metadata (state.1, label))
  intro gate member
  simp only [Word.xorConstantGates, List.mem_map] at member
  obtain ⟨index, _, rfl⟩ := member
  intro label
  cases port <;> rfl

private lemma loadedState_metadata (w : Nat) (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    metadata (loadedState w stream port highRemaining lowWidth bounded fits table state) =
      metadata state := by
  rw [loadedState_eq]
  exact resultWord_xor_metadata w port _ state

private lemma resultSetConstant_metadata (w : Nat) (stream : Fin 2) (port : WordPort)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (value : Fin (2 ^ w)) (state : RuntimeBank.Prefix w) :
    metadata (resultSetConstant
      ((Window.unlookup (Nat.le_succ w) stream port highRemaining lowWidth bounded fits).prepend
        (RuntimeWorkspace.encoding w)).result value state) = metadata state := by
  rw [resultSetConstant_eq]
  exact resultWord_xor_metadata w port _ state

/-- The actual loaded label, ordinary body, and field-result clearing label in that order. -/
def ordinaryOutput (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  resultSetConstant
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).result 0
    (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded occurrence
      (loadedState w stream .work1 highRemaining lowWidth bounded fits table state))

private lemma ordinaryOutput_metadata (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    metadata (ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
      table state) = metadata state := by
  unfold ordinaryOutput
  rw [resultSetConstant_metadata,
    ordinaryBody_metadata w positive stream (highRemaining + lowWidth) bounded occurrence ordinary,
    loadedState_metadata]

private lemma cleanSelector_of_metadata_eq {w : Nat} (first second : RuntimeBank.Prefix w)
    (same : metadata first = metadata second) (clean : Window.CleanSelectorPool second.2) :
    Window.CleanSelectorPool first.2 := by
  have pool := congrArg (fun value : Metadata w => value.1) same
  have extra := congrArg (fun value : Metadata w => value.2.2.2) same
  exact ⟨pool.trans clean.1, extra.trans clean.2⟩

private lemma digitEnabled_of_metadata_eq {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (first second : RuntimeBank.Prefix w)
    (same : metadata first = metadata second) :
    Window.Control.digitEnabled (w + 1) stream width bounded first.2 =
      Window.Control.digitEnabled (w + 1) stream width bounded second.2 := by
  have readings : ∀ index,
      (Window.digitBit (w + 1) stream width bounded index).get first.2 =
        (Window.digitBit (w + 1) stream width bounded index).get second.2 := by
    intro index
    rcases first with ⟨firstWorkspace,
      ⟨⟨⟨⟨firstRegisters, firstPool⟩, firstNumerator⟩, firstFlags⟩, firstSuffix⟩⟩
    rcases second with ⟨secondWorkspace,
      ⟨⟨⟨⟨secondRegisters, secondPool⟩, secondNumerator⟩, secondFlags⟩, secondSuffix⟩⟩
    have flags := congrArg (fun value : Metadata w => value.2.1) same
    have suffix := congrArg (fun value : Metadata w => value.2.2) same
    cases flags
    cases suffix
    refine Fin.cases ?_ (fun index => ?_) index
    · change (Window.streamBit (w + 1) stream).get _ =
        (Window.streamBit (w + 1) stream).get _
      unfold Window.streamBit
      split_ifs <;> rfl
    · rfl
  unfold Window.Control.digitEnabled
  simp_rw [readings]

/-- The complete real N value survives loading, the ordinary body, and result clearing. -/
lemma ordinaryOutput_normal (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    (Window.Control.normalBit (w + 1)).get
      (ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
        table state).2 = (Window.Control.normalBit (w + 1)).get state.2 :=
  congrArg (fun value : Metadata w => value.2.1.2.1)
    (ordinaryOutput_metadata w positive stream highRemaining lowWidth bounded fits occurrence
      ordinary table state)

/-- The entire original selector pool, including all extra bits, remains clean. -/
lemma ordinaryOutput_cleanSelector (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) (clean : Window.CleanSelectorPool state.2) :
    Window.CleanSelectorPool (ordinaryOutput w positive stream highRemaining lowWidth bounded
      fits occurrence table state).2 :=
  cleanSelector_of_metadata_eq _ state
    (ordinaryOutput_metadata w positive stream highRemaining lowWidth bounded fits occurrence
      ordinary table state) clean

/-- The original full digit is retained, including the selected stream and every address bit. -/
lemma ordinaryOutput_digitEnabled (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded
      (ordinaryOutput w positive stream highRemaining lowWidth bounded fits occurrence
        table state).2 =
      Window.Control.digitEnabled (w + 1) stream (highRemaining + lowWidth) bounded state.2 :=
  digitEnabled_of_metadata_eq stream (highRemaining + lowWidth) bounded _ state
    (ordinaryOutput_metadata w positive stream highRemaining lowWidth bounded fits occurrence
      ordinary table state)

/-- The literal first and second ordinary query labels, without another seed operation. -/
def firstTwoOutput (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (horizontal vertical : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) : RuntimeBank.Prefix w :=
  ordinaryOutput w positive stream highRemaining lowWidth bounded fits 1 vertical
    (ordinaryOutput w positive stream highRemaining lowWidth bounded fits 0 horizontal state)

private lemma firstTwoOutput_metadata (w : Nat) (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w)
    (horizontal vertical : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (state : RuntimeBank.Prefix w) :
    metadata (firstTwoOutput w positive stream highRemaining lowWidth bounded fits
      horizontal vertical state) = metadata state :=
  (ordinaryOutput_metadata w positive stream highRemaining lowWidth bounded fits 1
    (by decide) vertical _).trans
      (ordinaryOutput_metadata w positive stream highRemaining lowWidth bounded fits 0
        (by decide) horizontal state)

/-- Metadata equality transports the actual preparation while retaining the complete label. -/
private lemma divisionPrepare_of_metadata_eq {w : Nat} (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (before after : RuntimeBank.Prefix w)
    (sameMetadata : metadata after = metadata before)
    (beforeClean : Window.CleanSelectorPool before.2)
    (beforeN0 : (Window.Control.normalBit (w + 1)).get before.2 = false) :
    let digit := Window.Control.digitEnabled (w + 1) stream width bounded before.2
    let prepared : RuntimeBank.Prefix w := (after.1,
      Window.Control.prepareStep (w + 1) stream width bounded
        (Window.Enable.step (w + 1) stream width bounded after.2))
    (Window.Control.normalBit (w + 1)).get after.2 = false ∧
      Window.CleanSelectorPool after.2 ∧
      prepared = (after.1,
        if digit then (Window.Control.normalBit (w + 1)).flip after.2 else after.2) ∧
      (Window.Control.normalBit (w + 1)).get prepared.2 = digit := by
  intro digit prepared
  have clean : Window.CleanSelectorPool after.2 :=
    cleanSelector_of_metadata_eq after before sameMetadata beforeClean
  have normal : (Window.Control.normalBit (w + 1)).get after.2 = false :=
    (congrArg (fun value : Metadata w => value.2.1.2.1) sameMetadata).trans beforeN0
  have sameDigit :
      Window.Control.digitEnabled (w + 1) stream width bounded after.2 = digit :=
    digitEnabled_of_metadata_eq stream width bounded after before sameMetadata
  refine ⟨normal, clean, ?_, ?_⟩
  · exact congrArg (fun value : Window.Raw (w + 1) => (after.1, value))
      ((Window.Control.prepare_after_enable (w + 1) stream width bounded after.2 clean).trans
        (congrArg (fun selected : Bool =>
          if selected then (Window.Control.normalBit (w + 1)).flip after.2 else after.2) sameDigit))
  · exact (Window.Control.prepare_after_enable_normal (w + 1) stream width bounded
      after.2 clean normal).trans sameDigit

/-- The real division preparation after both query labels uses the original digit and N=0.
Its complete output is the same second-query label, with only temporary N possibly flipped. -/
lemma firstTwo_seeded_divisionPrepare (w : Nat) (positive : Nat.lt 0 w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (2 ^ lowWidth) w)
    (horizontal vertical : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (modulus : Nat) (seedWithin : Nat.le modulus.size (w + 1))
    (input numerator : Fin (2 ^ (w + 1))) (control work : Bool) (address : Window.Address)
    (workspace : RuntimeWorkspace.Data w) :
    let initial : RuntimeBank.Prefix w :=
      (workspace, (Inversion.Normal.Readout.seeded modulus (w + 1) seedWithin
        input numerator (control, (false, work)), (address, 0)))
    let afterQueries := firstTwoOutput w positive stream highRemaining lowWidth bounded fits
      horizontal vertical initial
    let digit := Window.Control.digitEnabled (w + 1) stream
      (highRemaining + lowWidth) bounded initial.2
    let prepared : RuntimeBank.Prefix w := (afterQueries.1,
      Window.Control.prepareStep (w + 1) stream (highRemaining + lowWidth) bounded
        (Window.Enable.step (w + 1) stream (highRemaining + lowWidth) bounded afterQueries.2))
    (Window.Control.normalBit (w + 1)).get afterQueries.2 = false ∧
      Window.CleanSelectorPool afterQueries.2 ∧
      prepared = (afterQueries.1,
        if digit then (Window.Control.normalBit (w + 1)).flip afterQueries.2
        else afterQueries.2) ∧
      (Window.Control.normalBit (w + 1)).get prepared.2 = digit := by
  intro initial afterQueries digit prepared
  have same : metadata afterQueries = metadata initial :=
    firstTwoOutput_metadata w positive stream highRemaining lowWidth bounded fits
      horizontal vertical initial
  have initialClean : Window.CleanSelectorPool initial.2 :=
    ⟨Inversion.Normal.Readout.seeded_cleanPool modulus (w + 1) seedWithin
      input numerator (control, (false, work)), rfl⟩
  have initialZero : (Window.Control.normalBit (w + 1)).get initial.2 = false :=
    congrArg (fun flags : Frame.Controls => flags.2.1)
      (Inversion.Normal.Readout.seeded_flags modulus (w + 1) seedWithin
        input numerator (control, (false, work)))
  exact divisionPrepare_of_metadata_eq stream (highRemaining + lowWidth) bounded
    initial afterQueries same initialClean initialZero

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
