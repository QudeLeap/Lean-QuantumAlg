/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Setter

/-! # The actual exceptional query retains its stored graph and every paid reference column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

lemma actual_exceptional_body_self_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (special : occurrence.val = 3) (state : Raw capacity)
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
  have actual := Query.Sparse.Sequence.exceptional_body_fullWord_set params within stream width
      bounded
    occurrence special state clean (fun _ => sourceLow) (fun _ => targetLow)
  have read := congrArg (fun current : Raw capacity => ports.target.value current.1) actual
  rw [resultWord_set_value] at read
  exact actual.trans (congrArg
    (fun value => resultSetConstant (resultWord (Nat.le_refl capacity) ports.target) value state)
      read.symm)


lemma actual_exceptional_seeded_body_set (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (Nat.pow 2 capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    after = resultSetConstant (resultWord (Nat.le_refl capacity)
      (QueryColumns.assignment occurrence).target)
      ((QueryColumns.assignment occurrence).target.value after.1) loaded := by
  let initial : Raw capacity :=
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
        address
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
  have actual := actual_exceptional_body_self_set params within stream (highRemaining + lowWidth)
      bounded
    occurrence special loaded (prepared_seeded_loaded_flags capacity stream highRemaining
      lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin
        input numerator flags address)
      ((congrArg Fin.val source).trans_lt (canonical _ _))
      ((congrArg Fin.val target).trans_lt targetBound)
  exact actual


lemma actual_exceptional_seeded_body_graph (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Nat.le (Arithmetic.Sparse.width params) capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (Nat.pow 2 capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : Nat.le (Arithmetic.Sparse.modulus params).size capacity)
    (input numerator : Fin (Nat.pow 2 capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : Nat.lt input.val (Arithmetic.Sparse.modulus params))
    (numeratorBound : Nat.lt numerator.val (Arithmetic.Sparse.modulus params))
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    (unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits).Graph
      (splitTable table) after := by
  intro initial loaded after
  let port := (QueryColumns.assignment occurrence).target
  let value : Fin (2 ^ capacity) := port.value after.1
  have actual : after = resultSetConstant (resultWord (Nat.le_refl capacity) port) value loaded :=
    actual_exceptional_seeded_body_set params within stream highRemaining lowWidth bounded fits
      table canonical seedWithin input numerator flags address inputBound numeratorBound
        occurrence special
  let keep := unlookup (Nat.le_refl capacity) stream .work1 highRemaining lowWidth bounded fits
  have kept := fullWord_set_graph capacity port (QueryColumns.assignment_target_ne occurrence).symm
    stream highRemaining lowWidth bounded fits value loaded (splitTable table)
    (Query.seeded_loadedGraph (Nat.le_refl capacity) stream highRemaining lowWidth bounded fits
      table (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address)
  exact (congrArg (fun raw : Raw capacity => keep.Graph (splitTable table) raw) actual).mpr kept


lemma actual_exceptional_seeded_body_high_clean (params : Arithmetic.Sparse.Parameters) {capacity
    : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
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
    actual_exceptional_seeded_body_set params within stream highRemaining lowWidth bounded fits
      table canonical seedWithin input numerator flags address inputBound numeratorBound
        occurrence special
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


lemma actual_exceptional_seeded_body_clear (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (table top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    let after := Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
      bounded occurrence loaded
    resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0 after =
      resultSetConstant (resultWord (Nat.le_refl capacity)
        (QueryColumns.assignment occurrence).target)
        ((QueryColumns.assignment occurrence).target.value after.1) initial := by
  let initial : Raw capacity :=
    seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
        address
  let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial
  have actual := actual_exceptional_seeded_body_set params within stream highRemaining lowWidth
      bounded fits
    table canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence special
  refine (congrArg (resultSetConstant (resultWord (Nat.le_refl capacity) .work1) 0) actual).trans ?_
  exact loaded_clear_after_target capacity stream highRemaining lowWidth bounded fits table
    (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
    (QueryColumns.assignment occurrence).target (QueryColumns.assignment_target_ne occurrence).symm
    ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.bodyStep params within stream (highRemaining + lowWidth)
        bounded occurrence loaded).1)


private lemma queryNumbers_exceptional_seeded (params : Arithmetic.Sparse.Parameters) {capacity :
    Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (wordTable : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top address, (wordTable top address).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
    QueryNumbers params within stream highRemaining lowWidth bounded fits wordTable occurrence
      initial := by
  intro initial
  constructor
  · exact Query.seeded_lookupClean stream highRemaining lowWidth bounded
      (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  · exact actual_exceptional_seeded_body_graph params within stream highRemaining lowWidth
      bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence special
  · exact actual_exceptional_seeded_body_high_clean params within stream highRemaining lowWidth
      bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence special
  · exact actual_exceptional_seeded_body_clear params within stream highRemaining lowWidth
      bounded fits
      wordTable canonical seedWithin input numerator flags address inputBound numeratorBound
      occurrence special


lemma input_seeded_exceptional_query_column (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (occurrence : Fin 6) (special : occurrence.val = 3) (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) occurrence)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    let parameters : RuntimeTable.CycleParameters (Data := Raw capacity)
        (encoding capacity) ctx capacity
        source.lowWidth source.highRemaining := source.parameters occurrence
    let wordTable : Bool → Fin (2 ^ (source.highRemaining + source.lowWidth)) →
        Fin (2 ^ capacity) := RuntimeTable.storedWordTable parameters store
    RuntimeTable.CycleStorage parameters store (Arithmetic.Sparse.modulus params) →
    let initial : Raw capacity :=
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input numerator flags
          address
    let stages : Raw capacity × Raw capacity × Raw capacity :=
      queryStages params within source.stream source.highRemaining source.lowWidth source.bounded
        source.fits wordTable occurrence initial
    let labels : (ctx.register.prod Reference).Index × (ctx.register.prod Reference).Index :=
      inputReferenceLabels source Reference reference initial stages.2.2
    HilbertOperator.BasisAction (R := ctx.register.prod Reference) (Index := Unit)
      (source.operator params within (services := services) occurrence
        environment Reference store path)
      ((NormalizedVector.invSqrt2 : ℂ) ^ capacity)
      (fun _ => labels.1) (fun _ => labels.2) := by
  intro parameters wordTable storage initial stages labels
  exact input_raw_query_basis (services := services) params within source occurrence store
    environment Reference reference
    path initial storage
    (queryNumbers_exceptional_seeded params within source.stream source.highRemaining
        source.lowWidth
      source.bounded source.fits wordTable storage.canonical seedWithin input numerator flags
      address inputBound numeratorBound occurrence special)

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
