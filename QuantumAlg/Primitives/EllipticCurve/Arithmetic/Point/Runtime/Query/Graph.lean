/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Loading.Numeric

/-!
# The same source-table graph after actual ordinary runtime arithmetic

The real arithmetic body retains the complete loaded source word and every
original split-address observation. Its output therefore belongs to the same
table graph. Active arithmetic consumes its existing selected-input bounds;
disabled arithmetic needs no payload conditions. A genuine seeded label gives
the initial zero source and selector cleanliness, including every extra bit.
These label facts are the graph and cleanliness inputs to measured unlookup.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit EncodedBit.WindowLookup

private lemma stream_read_of_metadata_eq {w : Nat} (stream : Fin 2)
    (first second : RuntimeBank.Prefix w) (same : metadata first = metadata second) :
    (Window.streamBit (w + 1) stream).get first.2 =
      (Window.streamBit (w + 1) stream).get second.2 := by
  unfold Window.streamBit
  split_ifs
  · exact congrArg (fun value : Metadata w => value.2.1.1) same
  · exact congrArg (fun value : Metadata w => value.2.1.2.2) same

private lemma address_read_of_metadata_eq {w : Nat} (index : Fin 15)
    (first second : RuntimeBank.Prefix w) (same : metadata first = metadata second) :
    (Window.addressBit (w + 1) index).get first.2 =
      (Window.addressBit (w + 1) index).get second.2 :=
  congrArg (fun value : Metadata w => value.2.2.1.val.testBit (14 - index.val)) same

/-- The literal ordinary body retains the same table graph. Its arithmetic conditions concern
only the actual selected input, and are unused when the actual coherent control is false. -/
lemma ordinaryBodyStep_graph {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream (highRemaining + lowWidth) bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (admitted : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
        (ordinaryNumericInput stream (highRemaining + lowWidth) bounded state).2.1 = true →
      ((Window.QueryColumns.assignment occurrence).source.fieldValue w
        (ordinaryNumericInput stream (highRemaining + lowWidth) bounded state).2.1).val <
          spec.modulus ∧
      ((Window.QueryColumns.assignment occurrence).target.fieldValue w
        (ordinaryNumericInput stream (highRemaining + lowWidth) bounded state).2.1).val <
          spec.modulus)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) → Fin (2 ^ w))
    (graph : ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth
      bounded fits).prepend (RuntimeWorkspace.encoding w)).Graph table state) :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph table
        (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
          occurrence state) := by
  by_cases selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream (highRemaining + lowWidth) bounded state).2.1 = true
  · have sourceWord := ordinaryBodyStep_source_word positive stream
      (highRemaining + lowWidth) bounded occurrence ordinary spec state loaded selected
      (admitted selected).1 (admitted selected).2
    rw [Window.QueryColumns.assignment_source] at sourceWord
    have same := ordinaryBody_metadata w positive stream (highRemaining + lowWidth)
      bounded occurrence ordinary state
    apply UnlookupFrame.Graph.of_readouts _ table state _ graph
    · intro index
      change ((Window.resultWord (Nat.le_succ w) .work1).bit index).get
        (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
          occurrence state).2 =
        ((Window.resultWord (Nat.le_succ w) .work1).bit index).get state.2
      rw [Window.resultWord_get, Window.resultWord_get]
      exact congrArg (fun value : Fin (2 ^ (w + 1)) =>
        (Frame.Field.lowWord w value).val.testBit index.val) sourceWord
    · exact stream_read_of_metadata_eq stream _ state same
    · intro index
      exact address_read_of_metadata_eq ⟨index.val, by omega⟩ _ state same
    · intro index
      exact address_read_of_metadata_eq
        ⟨highRemaining + lowWidth - 1 - index.val, by omega⟩ _ state same
  · rw [ordinaryBodyStep_disabled positive stream (highRemaining + lowWidth) bounded
      occurrence ordinary state (Bool.eq_false_iff.mpr selected)]
    exact graph

/-- The actual seeded zero A establishes the graph, and the actual ordinary body retains it.
No independent table-graph or workspace certificate is required for this seeded input. -/
lemma seededOrdinaryBody_graph {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (seedWithin : spec.modulus.size ≤ w + 1)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (admitted :
      let initial : RuntimeBank.Prefix w :=
        (RuntimeWorkspace.withModulus w spec.extendedWord,
          (Inversion.Normal.Readout.seeded spec.modulus (w + 1) seedWithin
            input numerator flags, (address, 0)))
      let actualInput := ordinaryNumericInput stream (highRemaining + lowWidth) bounded
        (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get actualInput.2.1 = true →
        ((Window.QueryColumns.assignment occurrence).source.fieldValue w actualInput.2.1).val <
          spec.modulus ∧
        ((Window.QueryColumns.assignment occurrence).target.fieldValue w actualInput.2.1).val <
          spec.modulus) :
    let initial : RuntimeBank.Prefix w :=
      (RuntimeWorkspace.withModulus w spec.extendedWord,
        (Inversion.Normal.Readout.seeded spec.modulus (w + 1) seedWithin
          input numerator flags, (address, 0)))
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph (splitTable table)
        (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded occurrence
          (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)) := by
  intro initial
  exact ordinaryBodyStep_graph positive stream highRemaining lowWidth bounded fits
    occurrence ordinary spec _
    (loadedNumericInput_workspace stream highRemaining lowWidth bounded fits table initial)
    admitted (splitTable table)
    (seeded_loadedGraph w stream highRemaining lowWidth bounded fits table
      spec.modulus seedWithin input numerator flags address
      (RuntimeWorkspace.withModulus w spec.extendedWord))

/-- The same original seeded selector is clean at unlookup after the real ordinary body,
without any active-arithmetic, source-bound, or target-bound condition. -/
lemma seededOrdinaryBody_unlookupClean {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ w) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (modulus : Nat) (seedWithin : modulus.size ≤ w + 1)
    (input numerator : Fin (2 ^ (w + 1))) (flags : Frame.Controls) (address : Window.Address)
    (workspace : RuntimeWorkspace.Data w)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w)) :
    let initial : RuntimeBank.Prefix w :=
      (workspace, (Inversion.Normal.Readout.seeded modulus (w + 1) seedWithin
        input numerator flags, (address, 0)))
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).high.CleanFrom 0
        (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded occurrence
          (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial)) := by
  intro initial
  let loaded := loadedState w stream .work1 highRemaining lowWidth bounded fits table initial
  let after := runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
    occurrence loaded
  have initialClean : Window.CleanSelectorPool initial.2 :=
    ⟨Inversion.Normal.Readout.seeded_cleanPool modulus (w + 1) seedWithin
      input numerator flags, rfl⟩
  have loadedClean : Window.CleanSelectorPool loaded.2 :=
    cleanSelector_of_metadata_eq loaded initial
      (loadedState_metadata w stream .work1 highRemaining lowWidth bounded fits table initial)
      initialClean
  have afterClean : Window.CleanSelectorPool after.2 :=
    cleanSelector_of_metadata_eq after loaded
      (ordinaryBody_metadata w positive stream (highRemaining + lowWidth) bounded
        occurrence ordinary loaded) loadedClean
  intro index _
  exact Window.selector_prefix_clean (w + 1) stream highRemaining (by omega)
    index after.2 afterClean

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
