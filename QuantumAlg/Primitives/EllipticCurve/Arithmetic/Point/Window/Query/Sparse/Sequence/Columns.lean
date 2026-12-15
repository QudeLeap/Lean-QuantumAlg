/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Cycle.Graph

/-! # Complete ordinary query target values and the unchanged stored-table graph. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
open ClassicalRoutines.EllipticCurve ClassicalAlgorithms.EllipticCurve
noncomputable section

private lemma resultWord_set_value (capacity : Nat) (port : WordPort)
    (value : Fin (2 ^ capacity)) (state : Raw capacity) :
    port.value (resultSetConstant (resultWord (Nat.le_refl capacity) port) value state).1 =
      value := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := resultSetConstant_get (resultWord (Nat.le_refl capacity) port)
    (resultWord_distinct (Nat.le_refl capacity) port) value state index
  change (port.bit capacity index).get
    (resultSetConstant (resultWord (Nat.le_refl capacity) port) value state).1 = _ at actual
  exact (WordPort.bit_get capacity port index _).symm.trans actual

lemma body_active_full_numeric (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (selected : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream width bounded state))
      (Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 = true)
    (sourceCanonical : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream width bounded state))
      Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetBound : ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params) :
    let grouped := ((Placement.layout within (QueryColumns.assignment occurrence)).grouping
      (Query.Sparse.Sequence.preparedPoint stream width bounded state))
    ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.bodyStep params within stream width bounded occurrence state).1).val =
      (Arithmetic.Sparse.ModularAddition.modularSumWord params
        grouped.1.1.1.1 grouped.1.1.1.2).val := by
  let ports := QueryColumns.assignment occurrence
  let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
  have targetLow : let grouped := (Placement.layout within ports).grouping prepared
      Arithmetic.Sparse.Canonical params grouped.1.1.1.2 := by
    change (((Placement.layout within ports).grouping prepared).1.1.1.2).val < _
    rw [Placement.grouping_target]
    have value := Query.Sparse.Source.Word.fieldValue_eq_full (Arithmetic.Sparse.width params)
      ports.target prepared (targetBound.trans (Arithmetic.Sparse.modulus_lt_capacity params))
    exact value.trans_lt targetBound
  have actual := Query.Sparse.Sequence.body_fullWord_set params within stream width bounded
    occurrence ordinary state clean (fun _ => sourceCanonical) (fun _ => targetLow)
  have read := congrArg (fun current : Raw capacity => ports.target.value current.1) actual
  rw [resultWord_set_value] at read
  exact (congrArg Fin.val read).trans
    (Query.Sparse.Source.Word.ordinary_active_value params within ports prepared clean
      selected sourceCanonical targetBound)

private lemma fullWord_ne_source (capacity : Nat) (target : WordPort)
    (different : target ≠ .work1) (bit index : Fin capacity) :
    ((resultWord (Nat.le_refl capacity) target).bit bit).wire ≠
      ((resultWord (Nat.le_refl capacity) .work1).bit index).wire := by
  intro same
  apply WordPort.fieldBit_ports_disjoint (Nat.le_refl capacity) target .work1
    different bit index
  apply Fin.ext
  exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) same

private lemma fullWord_set_graph (capacity : Nat) (target : WordPort)
    (different : target ≠ .work1) (stream : Fin 2) (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ capacity)
    (value : Fin (2 ^ capacity)) (state : Raw capacity)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) → Fin (2 ^ capacity))
    (graph : (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits).Graph table state) :
    (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
      table (resultSetConstant (resultWord (Nat.le_refl capacity) target) value state) := by
  apply UnlookupFrame.Graph.of_readouts _ table state _ graph
  · intro index
    exact resultSetConstant_observed (resultWord (Nat.le_refl capacity) target) value
      ((resultWord (Nat.le_refl capacity) .work1).bit index)
      (fun bit => fullWord_ne_source capacity target different bit index) state
  · exact resultSetConstant_observed (resultWord (Nat.le_refl capacity) target) value
      (streamBit capacity stream)
      (fun bit => resultWord_stream (Nat.le_refl capacity) target bit stream) state
  · intro index
    exact resultSetConstant_observed (resultWord (Nat.le_refl capacity) target) value
      (addressBit capacity ⟨index.val, by have bound := index.isLt; omega⟩)
      (fun bit => resultWord_address (Nat.le_refl capacity) target bit _) state
  · intro index
    exact resultSetConstant_observed (resultWord (Nat.le_refl capacity) target) value
      (lowAddress capacity highRemaining lowWidth bounded index)
      (fun bit => resultWord_address (Nat.le_refl capacity) target bit _) state

lemma actual_body_graph (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded state) = false)
    (sourceCanonical : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded state))
      (Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 =
        true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.1)
    (targetCanonical : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded state))
      (Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 =
        true →
        Arithmetic.Sparse.Canonical params grouped.1.1.1.2)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) → Fin (2 ^ capacity))
    (graph : (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits).Graph table state) :
    (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
      table (Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
        bounded occurrence state) := by
  rw [Query.Sparse.Sequence.body_fullWord_set params within stream
    (highRemaining + lowWidth) bounded occurrence ordinary state clean
    sourceCanonical targetCanonical]
  exact fullWord_set_graph capacity (QueryColumns.assignment occurrence).target
    (QueryColumns.assignment_target_ne occurrence).symm stream highRemaining lowWidth
    bounded fits _ state table graph

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
