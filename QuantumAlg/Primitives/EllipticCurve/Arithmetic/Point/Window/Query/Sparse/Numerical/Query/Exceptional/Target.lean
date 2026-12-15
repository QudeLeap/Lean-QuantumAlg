/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control.Word

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Reference

/-! # The fourth query's actual complete target and negative-normal numerical branch -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit BinaryLabelEncoding EncodedBit.WindowLookup
noncomputable section

lemma exceptional_body_active_full_numeric (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) (occurrence : Fin 6) (special : occurrence.val = 3)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (selected : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream width bounded state))
      ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
            = true)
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
  have actual := Query.Sparse.Sequence.exceptional_body_fullWord_set params within stream width
      bounded
    occurrence special state clean (fun _ => sourceCanonical) (fun _ => targetLow)
  have read := congrArg (fun current : Raw capacity => ports.target.value current.1) actual
  rw [resultWord_set_value] at read
  exact (congrArg Fin.val read).trans
    (Query.Sparse.Source.Word.exceptional_active_value params within ports prepared clean
      selected sourceCanonical targetBound)

lemma actual_exceptional_active_raw_sum (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (special : occurrence.val = 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (active : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream width bounded state))
      ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
            = true)
    (sourceBound : (WordPort.work1.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params)
    (targetBound : ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val <
        Arithmetic.Sparse.modulus params) :
    ((QueryColumns.assignment occurrence).target.value
      (Query.Sparse.bodyStep params within stream width bounded occurrence state).1).val =
      ((WordPort.work1.value (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val +
        ((QueryColumns.assignment occurrence).target.value
          (Query.Sparse.Sequence.preparedPoint stream width bounded state)).val) %
            Arithmetic.Sparse.modulus params := by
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
  have actual := exceptional_body_active_full_numeric params within stream width bounded
      occurrence special
    state clean active sourceLow targetBound
  refine actual.trans ?_
  change (_ + _) % Arithmetic.Sparse.modulus params = _
  rw [Placement.grouping_source, Placement.grouping_target, portsSource, sourceField, targetField]


lemma exceptional_assignment_target (occurrence : Fin 6) (special : occurrence.val = 3) :
    (QueryColumns.assignment occurrence).target = .numerator := by
  have other : ¬ (occurrence.val = 0 ∨ occurrence.val = 2 ∨ occurrence.val = 4) := by omega
  unfold QueryColumns.assignment
  rw [ite_eq_right other]

/-- The disabled negative-normal branch fixes the entire actual body label. -/
lemma actual_exceptional_body_inactive (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6)
    (special : occurrence.val = 3) (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream width bounded state) = false)
    (inactive : let grouped := ((Placement.layout within
      (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream width bounded state))
      ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
            = false) :
    Query.Sparse.bodyStep params within stream width bounded occurrence state = state := by
  let ports := QueryColumns.assignment occurrence
  let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
  let grouped := (Placement.layout within ports).grouping prepared
  have disabled : ((Query.Sparse.enable params within ports).get grouped.2 &&
      !(Query.Sparse.normal params within ports).get grouped.2) = false := inactive
  have impossible : ((Query.Sparse.enable params within ports).get grouped.2 &&
      !(Query.Sparse.normal params within ports).get grouped.2) = true → False := by
    intro selected
    exact Bool.noConfusion (disabled.symm.trans selected)
  have actual := Query.Sparse.Sequence.exceptional_body_fullWord_set params within stream width
    bounded occurrence special state clean (fun selected => False.elim (impossible selected))
      (fun selected => False.elim (impossible selected))
  have rebuilt := Query.Sparse.Source.Word.arithmeticState_reconstruct params within ports
    prepared clean
  have fixed := Query.Sparse.exceptional_inactive params within ports grouped.1.1.1.1
    grouped.1.1.1.2 grouped.2.1 grouped.2.2 disabled
  have pointFixed : Query.Sparse.exceptionalStep params within ports prepared = prepared :=
    (congrArg (Query.Sparse.exceptionalStep params within ports) rebuilt).symm.trans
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

/-- Every complete original Raw coordinate is retained apart from the actual calculated Y. -/
lemma seeded_exceptional_target_raw (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (occurrence : Fin 6) (special : occurrence.val = 3) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    let stages := queryStages params within stream highRemaining lowWidth bounded fits table
      occurrence initial
    stages.2.2 = seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input
      ((QueryColumns.assignment occurrence).target.value stages.2.1.1) flags address := by
  intro initial stages
  have target := exceptional_assignment_target occurrence special
  change resultSetConstant (resultWord (Nat.le_refl capacity)
    (QueryColumns.assignment occurrence).target)
    ((QueryColumns.assignment occurrence).target.value stages.2.1.1) initial = _
  rw [target]
  exact Inversion.Normal.Readout.seeded_window_setNumerator (Arithmetic.Sparse.modulus params)
    capacity seedWithin input numerator flags _ (address, 0)

/-- Every real paid outcome has the same complete seeded target, without an execution premise. -/
lemma input_seeded_exceptional_target_column (params : Arithmetic.Sparse.Parameters) {capacity :
    Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (within : Arithmetic.Sparse.width params ≤ capacity) (source : Query.Sparse.Inputs capacity ctx)
    (occurrence : Fin 6) (special : occurrence.val = 3) (store : Store ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) (Reference : Register) (reference : Reference.Index)
    (path : source.Outcome (services := services) occurrence)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage : RuntimeTable.CycleStorage (source.parameters occurrence) store
      (Arithmetic.Sparse.modulus params)) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    let stages := queryStages params within source.stream source.highRemaining source.lowWidth
      source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters occurrence) store) occurrence initial
    HilbertOperator.applyVec
      (source.operator params within occurrence environment Reference store path)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical _) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector capacity (encodedReferenceVector (Data := Raw capacity)
        (encoding := encoding capacity) (ctx := ctx) (QubitLayout.canonical _) source.sameWires
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin input
          ((QueryColumns.assignment occurrence).target.value stages.2.1.1) flags address)
        (Reference := Reference) reference) := by
  intro initial stages
  have action := input_seeded_exceptional_query_column params within source occurrence special
    store environment Reference reference path seedWithin input numerator flags address
    inputBound numeratorBound storage
  have target := seeded_exceptional_target_raw params within source.stream source.highRemaining
    source.lowWidth source.bounded source.fits
    (RuntimeTable.storedWordTable (source.parameters occurrence) store) seedWithin
    input numerator flags address occurrence special
  exact target_basisAction_transport (R := ctx.register.prod Reference)
    (fun state : Raw capacity =>
      (measuredEncodedBasis (Data := Raw capacity) (encoding := encoding capacity)
        (ctx := ctx) (QubitLayout.canonical (encoding capacity).width) source.sameWires state,
        reference)) target action

/-- The actual retained native negative control is the original physical window N reading. -/
private lemma prepared_exceptional_normal_get (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (ports : PortAssignment)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
    (Query.Sparse.normal params within ports).get
      ((Placement.layout within ports).grouping prepared).2 =
      (Control.normalBit capacity).get state := by
  have original := Placement.savedNormal_get within ports
    (Query.Sparse.Sequence.preparedPoint stream width bounded state)
  change (Placement.savedNormal within ports).get
    ((Placement.layout within ports).grouping _).2.2 = _
  refine original.trans ?_
  have retained := Enable.step_other capacity stream width bounded (Control.normalBit capacity)
    (Control.flag_normal_ne capacity) state
  refine Eq.trans ?_ retained
  unfold Query.Sparse.Sequence.preparedPoint
  rw [streamPlacement_grouping]
  split_ifs <;> rfl

/-- The actual prepared native selector reads the original E step and physical N system. -/
private lemma prepared_exceptional_control_get (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (ports : PortAssignment)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (state : Raw capacity) :
    let prepared := Query.Sparse.Sequence.preparedPoint stream width bounded state
    let grouped := (Placement.layout within ports).grouping prepared
    ((Query.Sparse.enable params within ports).get grouped.2 &&
      !(Query.Sparse.normal params within ports).get grouped.2) =
      ((Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
        (Enable.step capacity stream width bounded state).1 &&
          !(Control.normalBit capacity).get state) := by
  exact congrArg₂ (fun enabled normal : Bool => enabled && !normal)
    (prepared_enable_get params within ports stream width bounded state)
    (prepared_exceptional_normal_get params within ports stream width bounded state)

/-- The real table load preserves the original seeded N bit for every value of that bit. -/
private lemma seeded_loaded_normal_get {capacity : Nat} (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (modulus : Nat) (seedWithin : modulus.size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    let initial := seededQueryRaw modulus capacity seedWithin input numerator flags address
    (Control.normalBit capacity).get (Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial) = flags.2.1 := by
  intro initial
  have original := (pointBit_get capacity (Frame.normalBit capacity) initial).trans
    ((Frame.normalBit_get capacity initial.1).trans
      (congrArg (fun controls : Frame.Controls => controls.2.1)
        (Inversion.Normal.Readout.seeded_flags modulus capacity seedWithin input numerator flags)))
  exact (Query.loadedState_observed (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
    bounded fits table initial (Control.normalBit capacity)
    (fun index => (Control.normal_payload_ne capacity .work1 index).symm)).trans original

/-- The exceptional assignment reads the complete original seeded numerator word. -/
private lemma seeded_exceptional_target_get (modulus capacity : Nat)
    (seedWithin : modulus.size ≤ capacity) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) (occurrence : Fin 6)
    (special : occurrence.val = 3) :
    ((QueryColumns.assignment occurrence).target.value
      (seededQueryRaw modulus capacity seedWithin input numerator flags address).1) =
        numerator := by
  rw [exceptional_assignment_target occurrence special]
  exact Inversion.Normal.Readout.seeded_numerator modulus capacity seedWithin input numerator flags

/-- The actual final Y assignment reads the same complete after-body target value. -/
lemma exceptional_final_y_observation (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (initial : Raw capacity) :
    (WordPort.numerator.value
      (queryStages params within stream highRemaining lowWidth bounded fits table
        (3 : Fin 6) initial).2.2.1).val =
      (targetNumericData params within stream highRemaining lowWidth bounded fits table
        (3 : Fin 6) initial).1 := by
  let occurrence : Fin 6 := (3 : Fin 6)
  let ports := QueryColumns.assignment occurrence
  let stages := queryStages params within stream highRemaining lowWidth bounded fits table
    occurrence initial
  have reading : ports.target.value stages.2.2.1 = ports.target.value stages.2.1.1 :=
    resultWord_set_value capacity ports.target _ initial
  exact (congrArg (fun word : Fin (2 ^ capacity) => word.val) reading).trans
    (targetNumericData_left params within stream highRemaining lowWidth bounded fits table
      occurrence initial).symm

section
attribute [local irreducible] targetNumericData

/-- The real active query adds the selected original table word to the canonical target. -/
private lemma exceptional_query_active_numeric_data (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) (initial : Raw capacity)
    (sourceZero : ∀ index : Fin capacity,
      ((resultWord (Nat.le_refl capacity) .work1).bit index).get initial = false)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) = false)
    (targetCanonical : ((QueryColumns.assignment occurrence).target.value initial.1).val <
      Arithmetic.Sparse.modulus params) :
    let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial
    let grouped : Placement.Data within (QueryColumns.assignment occurrence) :=
      (Placement.layout within (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded loaded)
    let numbers : Nat × Nat := targetNumericData params within stream highRemaining lowWidth
      bounded fits table occurrence initial
    ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
      !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
      = true →
      numbers.1 = numbers.2 := by
  intro loaded grouped numbers active
  let ports : PortAssignment := QueryColumns.assignment occurrence
  have source := prepared_loaded_source_value capacity stream highRemaining lowWidth bounded fits
    table initial sourceZero
  have target := prepared_loaded_target_value capacity stream highRemaining lowWidth bounded fits
    table initial ports.target (QueryColumns.assignment_target_ne occurrence)
  have actual := actual_exceptional_active_raw_sum params within stream
    (highRemaining + lowWidth) bounded occurrence special loaded clean active
    ((congrArg Fin.val source).trans_lt (canonical _ _))
    ((congrArg Fin.val target).trans_lt targetCanonical)
  have numeric := modular_sum_of_reads actual (congrArg Fin.val source) (congrArg Fin.val target)
  exact (targetNumericData_left params within stream highRemaining lowWidth bounded fits table
    occurrence initial).trans (numeric.trans
      (targetNumericData_right params within stream highRemaining lowWidth bounded fits table
        occurrence initial).symm)

/-- Inactive query target reads are unchanged on arbitrary whole binary input labels. -/
private lemma exceptional_query_inactive_numeric_data (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (occurrence : Fin 6) (special : occurrence.val = 3) (initial : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) = false)
    :
    let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial
    let grouped : Placement.Data within (QueryColumns.assignment occurrence) :=
      (Placement.layout within (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded loaded)
    let numbers : Nat × Nat := targetNumericData params within stream highRemaining lowWidth
      bounded fits table occurrence initial
    ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
      !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
      = false →
      numbers.1 = ((QueryColumns.assignment occurrence).target.value initial.1).val := by
  intro loaded grouped numbers inactive
  let ports : PortAssignment := QueryColumns.assignment occurrence
  have target := prepared_loaded_target_value capacity stream highRemaining lowWidth bounded fits
    table initial ports.target (QueryColumns.assignment_target_ne occurrence)
  have fixed := actual_exceptional_body_inactive params within stream
    (highRemaining + lowWidth) bounded occurrence special loaded clean inactive
  have retained := (prepared_port_value capacity stream ports.target (highRemaining + lowWidth)
    bounded loaded).symm.trans target
  have numeric := (congrArg (fun state : Raw capacity => (ports.target.value state.1).val)
    fixed).trans (congrArg (fun word : Fin (2 ^ capacity) => word.val) retained)
  exact (targetNumericData_left params within stream highRemaining lowWidth bounded fits table
    occurrence initial).trans numeric

/-- Exact Bool and Nat observations transport the selected and unchanged scalar branches. -/
private lemma numeric_branch_read_congr {observed selected beforeValue afterValue : Nat}
    {originalControl transportedControl : Bool}
    (reading : observed = if originalControl then selected else beforeValue)
    (control : originalControl = transportedControl) (initial : beforeValue = afterValue) :
    observed = if transportedControl then selected else afterValue :=
  reading.trans (congrArg₂
    (fun (branch : Bool) (value : Nat) => if branch then selected else value) control initial)

private lemma numeric_branch_choice (enabled : Bool) (observed selected unchanged : Nat)
    (selected_eq : enabled = true → observed = selected)
    (unchanged_eq : enabled = false → observed = unchanged) :
    observed = if enabled then selected else unchanged := by
  cases enabled
  · exact unchanged_eq rfl
  · exact selected_eq rfl

/-- The real native query has its exact two target observations on every valid full Raw input. -/
private lemma exceptional_query_native_numeric_data (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) (initial : Raw capacity)
    (sourceZero : ∀ index : Fin capacity,
      ((resultWord (Nat.le_refl capacity) .work1).bit index).get initial = false)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) = false)
    (targetCanonical : ((QueryColumns.assignment occurrence).target.value initial.1).val <
      Arithmetic.Sparse.modulus params) :
    let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial
    let grouped : Placement.Data within (QueryColumns.assignment occurrence) :=
      (Placement.layout within (QueryColumns.assignment occurrence)).grouping
        (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded loaded)
    let numbers : Nat × Nat := targetNumericData params within stream highRemaining lowWidth
      bounded fits table occurrence initial
    numbers.1 =
      if ((Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
        !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2)
      then numbers.2 else ((QueryColumns.assignment occurrence).target.value initial.1).val := by
  intro loaded grouped numbers
  let enabled : Bool :=
    (Query.Sparse.enable params within (QueryColumns.assignment occurrence)).get grouped.2 &&
      !(Query.Sparse.normal params within (QueryColumns.assignment occurrence)).get grouped.2
  let unchanged := ((QueryColumns.assignment occurrence).target.value initial.1).val
  change numbers.1 = if enabled then numbers.2 else unchanged
  exact numeric_branch_choice enabled numbers.1 numbers.2 unchanged
    (exceptional_query_active_numeric_data params within stream highRemaining lowWidth bounded
      fits table canonical occurrence special initial sourceZero clean targetCanonical)
    (exceptional_query_inactive_numeric_data params within stream highRemaining lowWidth bounded
      fits table occurrence special initial clean)

/-- The real loaded query has its exact two target observations on every valid full Raw input. -/
private lemma exceptional_query_numeric_data (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (occurrence : Fin 6) (special : occurrence.val = 3) (initial : Raw capacity)
    (sourceZero : ∀ index : Fin capacity,
      ((resultWord (Nat.le_refl capacity) .work1).bit index).get initial = false)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get
      (Query.Sparse.Sequence.preparedPoint stream (highRemaining + lowWidth) bounded
        (Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
          bounded fits table initial)) = false)
    (targetCanonical : ((QueryColumns.assignment occurrence).target.value initial.1).val <
      Arithmetic.Sparse.modulus params) :
    let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial
    let numbers : Nat × Nat := targetNumericData params within stream highRemaining lowWidth
      bounded fits table occurrence initial
    numbers.1 =
      if ((Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
          (Enable.step capacity stream (highRemaining + lowWidth) bounded loaded).1 &&
        !(Control.normalBit capacity).get loaded)
      then numbers.2 else ((QueryColumns.assignment occurrence).target.value initial.1).val := by
  intro loaded numbers
  have raw := exceptional_query_native_numeric_data params within stream highRemaining lowWidth
    bounded fits table canonical occurrence special initial sourceZero clean targetCanonical
  have control := prepared_exceptional_control_get params within
    (QueryColumns.assignment occurrence) stream (highRemaining + lowWidth) bounded loaded
  exact numeric_branch_read_congr raw control rfl

private lemma seeded_exceptional_native_readout (params : Arithmetic.Sparse.Parameters)
  {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin input numerator flags address
    let loaded : Raw capacity := Query.loadedState (Nat.le_refl capacity) stream .work1
      highRemaining lowWidth bounded fits table initial
    let numbers : Nat × Nat :=
      targetNumericData params within stream highRemaining lowWidth bounded fits table
        (3 : Fin 6) initial
    numbers.1 =
      if ((Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
          (Enable.step capacity stream (highRemaining + lowWidth) bounded loaded).1 &&
        !(Control.normalBit capacity).get loaded)
      then numbers.2 else ((QueryColumns.assignment (3 : Fin 6)).target.value initial.1).val := by
  intro initial loaded numbers
  let occurrence : Fin 6 := 3
  have sourceZero := Query.seeded_source_zero (Nat.le_refl capacity)
    (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  have loadedFlags := prepared_seeded_loaded_flags capacity stream highRemaining lowWidth bounded
    fits table (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  have targetBound := seeded_assignment_bound (Arithmetic.Sparse.modulus params) capacity seedWithin
    input numerator flags inputBound numeratorBound occurrence
  exact exceptional_query_numeric_data params within stream highRemaining lowWidth bounded
    fits table canonical occurrence rfl initial sourceZero loadedFlags targetBound

private lemma seeded_exceptional_control_agrees (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
      input numerator flags address
    let loaded := Query.loadedState (Nat.le_refl capacity) stream .work1 highRemaining lowWidth
      bounded fits table initial
    ((Call.Phase.Enable.flag capacity (Call.Phase.Enable.capacity_pos params within)).get
        (Enable.step capacity stream (highRemaining + lowWidth) bounded loaded).1 &&
      !(Control.normalBit capacity).get loaded) =
      (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial &&
        !flags.2.1) := by
  have enable := Query.seeded_enabledLoaded_enable (Nat.le_refl capacity) stream
    highRemaining lowWidth bounded fits table (Arithmetic.Sparse.modulus params) seedWithin
    input numerator flags address
  have normal := seeded_loaded_normal_get stream highRemaining lowWidth bounded fits table
    (Arithmetic.Sparse.modulus params) seedWithin input numerator flags address
  exact congrArg₂ (fun enabled normal : Bool => enabled && !normal) enable normal

private lemma seeded_exceptional_before_y_value (modulus capacity : Nat)
    (seedWithin : modulus.size ≤ capacity) (input numerator : Fin (2 ^ capacity))
    (flags : Frame.Controls) (address : Address) :
    ((QueryColumns.assignment (3 : Fin 6)).target.value
      (seededQueryRaw modulus capacity seedWithin input numerator flags address).1).val =
        numerator.val :=
  congrArg (fun word : Fin (2 ^ capacity) => word.val)
    (seeded_exceptional_target_get modulus capacity seedWithin input numerator flags address 3 rfl)

/-- The actual negative-normal control gives table plus Y, or the original Y. -/
lemma seeded_exceptional_y_numeric (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (stream : Fin 2)
    (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ capacity))
    (canonical : ∀ top row, (table top row).val < Arithmetic.Sparse.modulus params)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    :
    let initial : Raw capacity := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      seedWithin input numerator flags address
    let numbers : Nat × Nat :=
      targetNumericData params within stream highRemaining lowWidth bounded fits table
        (3 : Fin 6) initial
    numbers.1 =
      if (Control.digitEnabled capacity stream (highRemaining + lowWidth) bounded initial &&
        !flags.2.1) then numbers.2
      else numerator.val := by
  intro initial numbers
  have raw := seeded_exceptional_native_readout params within stream highRemaining lowWidth
    bounded fits table canonical seedWithin input numerator flags address inputBound numeratorBound
  have gate := seeded_exceptional_control_agrees params within stream highRemaining lowWidth
    bounded fits table seedWithin input numerator flags address
  have retained := seeded_exceptional_before_y_value (Arithmetic.Sparse.modulus params) capacity
    seedWithin input numerator flags address
  exact numeric_branch_read_congr raw gate retained

end

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
