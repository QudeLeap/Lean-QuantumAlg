/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Arithmetic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Columns

/-! # Actual sparse numerical query setter -/

/-! # The actual complete ordinary body is determined by its own full target readout. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_body_self_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (ordinary : occurrence.val ≠ 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (sourceBound : (WordPort.work1.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params)
    (targetBound : ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params) :
    Query.Sparse.bodyStep params within stream width bounded occurrence state =
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value
          (Query.Sparse.bodyStep params within stream width bounded occurrence state).1) state := by
  let ports := QueryColumns.assignment occurrence
  let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
  have portsSource : ports.source = .work1 := QueryColumns.assignment_source occurrence
  have sourceField := Query.Sparse.Source.Word.fieldValue_eq_full (Arithmetic.Sparse.width params)
    .work1 prepared (sourceBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  have targetField := Query.Sparse.Source.Word.fieldValue_eq_full (Arithmetic.Sparse.width params)
    ports.target prepared (targetBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
  have sourceLow : let grouped := (Placement.layout within ports).grouping prepared
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1 := by
    change (((Placement.layout within ports).grouping prepared).1.1.1.1).val < _
    rw [Placement.grouping_source, portsSource]
    exact sourceField.trans_lt sourceBound
  have targetLow : let grouped := (Placement.layout within ports).grouping prepared
      Arithmetic.Sparse.Canonical params grouped.1.1.1.2 := by
    change (((Placement.layout within ports).grouping prepared).1.1.1.2).val < _
    rw [Placement.grouping_target]
    exact targetField.trans_lt targetBound
  have actual := Query.Sparse.Sequence.body_fullWord_set params within stream width bounded
    occurrence ordinary state clean (fun _ => sourceLow) (fun _ => targetLow)
  have read := congrArg (fun current : Raw capacity => ports.target.value current.1) actual
  rw [resultWord_set_value] at read
  exact actual.trans (congrArg
    (fun value => resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value state)
      read.symm)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The real seeded query body changes exactly its original complete target word. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_seeded_body_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    after = resultSetConstant (resultWord (Nat.le_refl capacity)
      (QueryColumns.assignment occurrence).target)
      ((QueryColumns.assignment occurrence).target.value after.1) loaded := by
  let initial : Raw capacity :=
    (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags, (address, 0))
  let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial
  have source := prepared_loaded_source_value capacity stream highRemaining lowWidth bounded fits
    table initial (Query.seeded_source_zero (Nat.le_refl capacity)
      (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address)
  have target := prepared_loaded_target_value capacity stream highRemaining lowWidth bounded fits
    table initial (QueryColumns.assignment occurrence).target
      (QueryColumns.assignment_target_ne occurrence)
  have targetBound := seeded_assignment_bound (Arithmetic.Sparse.modulus params) capacity
    seedWithin input numerator flags inputBound numeratorBound occurrence
  have actual := actual_body_self_set params within stream (highRemaining + lowWidth) bounded
    occurrence ordinary loaded (prepared_seeded_loaded_flags capacity stream highRemaining
      lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin
        input numerator flags address)
      ((congrArg Fin.val source).trans_lt (canonical _ _))
      ((congrArg Fin.val target).trans_lt targetBound)
  exact actual

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Actual body readouts retain the same original table graph and paid high-selector workspace. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_seeded_body_graph (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
      (splitTable table) after := by
  intro initial loaded after
  let target := (QueryColumns.assignment occurrence).target
  let value : Fin (2 ^ capacity) := target.value after.1
  let graph : Raw capacity → Prop :=
    (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
      (splitTable table)
  have actual : after = resultSetConstant (resultWord (Nat.le_refl capacity) target)
      value loaded :=
    actual_seeded_body_set params within stream highRemaining lowWidth bounded fits
      table canonical seedWithin input numerator flags address inputBound numeratorBound
        occurrence ordinary
  have loadedGraph : graph loaded :=
    Query.seeded_loadedGraph (Nat.le_refl capacity) stream highRemaining lowWidth bounded fits
      table (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  have retained : graph (resultSetConstant (resultWord (Nat.le_refl capacity) target)
      value loaded) :=
    fullWord_set_graph capacity target (QueryColumns.assignment_target_ne occurrence).symm
      stream highRemaining lowWidth bounded fits value loaded (splitTable table) loadedGraph
  exact (congrArg graph actual).mpr retained

lemma actual_seeded_body_high_clean (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    (selector capacity stream highRemaining
      ((Nat.le_add_right highRemaining lowWidth).trans bounded)).CleanFrom 0 after := by
  intro initial loaded after
  let lookup := selector capacity stream highRemaining
    ((Nat.le_add_right highRemaining lowWidth).trans bounded)
  have actual : after = resultSetConstant
      (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
      ((QueryColumns.assignment occurrence).target.value after.1) loaded :=
    actual_seeded_body_set params within stream highRemaining lowWidth bounded fits
      table canonical seedWithin input numerator flags address inputBound numeratorBound
        occurrence ordinary
  have original : lookup.CleanFrom 0 initial := by
    intro index _
    exact selector_prefix_clean capacity stream highRemaining
      ((Nat.le_add_right highRemaining lowWidth).trans bounded) index initial
      ⟨Inversion.Normal.Readout.seeded_cleanPool (Arithmetic.Sparse.modulus params) capacity
        seedWithin input numerator flags, rfl⟩
  have loadedClean := Query.loadedState_clean (Nat.le_refl capacity) stream .work1
    highRemaining lowWidth bounded fits table highRemaining
      ((Nat.le_add_right highRemaining lowWidth).trans bounded) initial original
  have preserved : lookup.CleanFrom 0 (resultSetConstant
      (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
      ((QueryColumns.assignment occurrence).target.value after.1) loaded) := by
    intro index later
    exact (resultSetConstant_observed
      (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target) _
      (lookup.stack index.succ)
      (fun bit => resultWord_stack (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target bit stream highRemaining
        ((Nat.le_add_right highRemaining lowWidth).trans bounded) index.succ) loaded).trans
      (loadedClean index later)
  exact (congrArg (fun current : Raw capacity => lookup.CleanFrom 0 current) actual).mpr preserved

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The complete cleared source label after the actual seeded lookup and a target update. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

private lemma source_target_separate (capacity : Nat) (port : WordPort)
    (different : port ≠ .work1) (source target : Fin capacity) :
    ((resultWord (Nat.le_refl capacity) .work1).bit source).wire ≠
      ((resultWord (Nat.le_refl capacity) port).bit target).wire := by
  intro same
  apply WordPort.fieldBit_ports_disjoint (Nat.le_refl capacity) .work1 port
    different.symm source target
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

lemma loaded_clear_after_target (capacity : Nat) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (target : WordPort) (different : target ≠ .work1) (value : Fin (2 ^ capacity)) :
    resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0
      (resultSetConstant (resultWord (Nat.le_refl capacity) target) value
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded
          fits table (Inversion.Normal.Readout.seeded modulus capacity seedWithin
            input numerator flags, (address, 0)))) =
      resultSetConstant (resultWord (Nat.le_refl capacity) target) value
        (Inversion.Normal.Readout.seeded modulus capacity seedWithin
          input numerator flags, (address, 0)) := by
  rw [resultSetConstant_comm_of_disjoint (encoding_surjective capacity)
    (resultWord (Nat.le_refl capacity) .work1) (resultWord (Nat.le_refl capacity) target)
    (resultWord_distinct (Nat.le_refl capacity) .work1)
    (resultWord_distinct (Nat.le_refl capacity) target)
    (source_target_separate capacity target different)]
  rw [seeded_loaded_clear]

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The real seeded query body followed by the original full source clear retains every label. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_seeded_body_clear (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0 after =
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value after.1) initial := by
  let initial : Raw capacity :=
    (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags, (address, 0))
  let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial
  have actual := actual_seeded_body_set params within stream highRemaining lowWidth bounded fits
    table canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence ordinary
  refine (congrArg (resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0) actual).trans ?_
  exact loaded_clear_after_target capacity stream highRemaining lowWidth bounded fits table
    (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
    (QueryColumns.assignment occurrence).target (QueryColumns.assignment_target_ne occurrence).symm
    ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
        bounded occurrence loaded).1)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # The actual disabled ordinary body fixes the entire full-capacity physical label. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma actual_body_inactive (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (ordinary : occurrence.val ≠ 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (inactive : (Call.Phase.Enable.flag capacity
      (Call.Phase.Enable.capacity_pos params within)).get
        (Enable.step capacity stream width bounded state).1 = false) :
    Query.Sparse.bodyStep params within stream width bounded occurrence state = state := by
  let ports := QueryColumns.assignment occurrence
  let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
  let grouped := (Placement.layout within ports).grouping prepared
  have disabled : (Query.Sparse.enable params within ports).get grouped.2 = false :=
    (prepared_enable_get params within ports stream width bounded state).trans inactive
  have impossible : (Query.Sparse.enable params within ports).get grouped.2 = true → False := by
    intro selected
    exact Bool.noConfusion (disabled.symm.trans selected)
  have actual := Query.Sparse.Sequence.body_fullWord_set params within stream width bounded
    occurrence ordinary state clean (fun selected => False.elim (impossible selected))
      (fun selected => False.elim (impossible selected))
  have rebuilt := Query.Sparse.Source.Word.arithmeticState_reconstruct params within ports
    prepared clean
  have fixed := Query.Sparse.ordinary_inactive params within ports grouped.1.1.1.1
    grouped.1.1.1.2 grouped.2.1 grouped.2.2 disabled
  have pointFixed : Query.Sparse.ordinaryStep params within ports prepared = prepared :=
    (congrArg (Query.Sparse.ordinaryStep params within ports) rebuilt).symm.trans
      (fixed.trans rebuilt)
  have value := congrArg ports.target.value pointFixed
  have retained := prepared_port_value capacity stream ports.target width bounded state
  refine actual.trans ?_
  rw [value, retained]
  apply resultSetConstant_self (encoding_surjective capacity)
    (resultWord (Nat.le_refl capacity) ports.target)
    (resultWord_distinct (Nat.le_refl capacity) ports.target)
  intro index
  exact WordPort.bit_get capacity ports.target index state.1

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

/-! # Inactive digits retain the complete query target after true paid loading. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section

lemma original_seeded_inactive_body_target (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3) :
    let initial : Raw capacity :=
      (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags, (address, 0))
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth) bounded
      occurrence loaded
    Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial = false →
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value after.1) initial = initial := by
  intro initial loaded after inactive
  have enable := (Query.seeded_enabledLoaded_enable (Nat.le_refl capacity) stream highRemaining
    lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin input numerator
    flags address).trans inactive
  have fixed := actual_body_inactive params within stream (highRemaining + lowWidth) bounded
    occurrence ordinary loaded (prepared_seeded_loaded_flags capacity stream highRemaining
      lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin input numerator
        flags address) enable
  have target := prepared_loaded_target_value capacity stream highRemaining lowWidth bounded fits
    table initial (QueryColumns.assignment occurrence).target
    (QueryColumns.assignment_target_ne occurrence)
  have value := (prepared_port_value capacity stream (QueryColumns.assignment occurrence).target
    (highRemaining + lowWidth) bounded loaded).symm.trans target
  change after = loaded at fixed
  rw [fixed, value]
  apply resultSetConstant_self (encoding_surjective capacity)
    (resultWord (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
    (resultWord_distinct (Nat.le_refl capacity) (QueryColumns.assignment occurrence).target)
  intro index
  exact WordPort.bit_get capacity (QueryColumns.assignment occurrence).target index initial.1

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
