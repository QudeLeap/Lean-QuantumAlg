/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Feedback
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Good
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Reference.Probability.Kernel

/-!
# The actual round advances the same persistent selector

Actual stored recovery, full-bank reset, and the fixed optional selector
leave an exact conditional reference law. The returned zero bank is ready
for the next paid source draw.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound

open Execution ClassicalRoutines
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev ResultShape (width : Nat) := CShape.option (.unsignedWord width)

/-- A present persistent option can hold only one of the two declared factors. -/
def SoundOrEmpty {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (value : (CShape.option (.unsignedWord width)).Value) : Prop :=
  ∀ word : Fin (2 ^ width), value = .optionSome (.unsignedWord word) →
    word.val = declared.leftFactor ∨ word.val = declared.rightFactor

/-- The incoming first-success option observes the two actual persistent cells. -/
def selectorInput {ctx : RuntimeCtx .quantum} {width : Nat} (refs : FeedbackRefs ctx width) :
    CInputRef ctx (.product .bit (.unsignedWord width)) :=
  .product (FirstAccepted.cellRead refs.selector.selection.accepted)
    (FirstAccepted.cellRead refs.selector.selection.selected)

private lemma lifted_write_read {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (ref : CWriteRef ctx shape) (count : Nat) :
    MeasurementCells.liftInput 2 (FirstAccepted.cellRead ref) count =
      FirstAccepted.cellRead (MeasurementCells.liftWrite 2 ref count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [MeasurementCells.liftInput, MeasurementCells.liftWrite, ih]
    rfl

/-- Both banks of allocated readouts preserve the same actual selector input. -/
lemma liftInput_selectorInput {ctx : RuntimeCtx .quantum} {width : Nat}
    (refs : FeedbackRefs ctx width) :
    CapacityObservation.liftInput ctx width (selectorInput refs) =
      selectorInput (liftFeedback refs) := by
  unfold CapacityObservation.liftInput selectorInput
  rw [show (CInputRef.product (FirstAccepted.cellRead refs.selector.selection.accepted)
      (FirstAccepted.cellRead refs.selector.selection.selected)).underRetained
      ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh =
    CInputRef.product
      (FirstAccepted.cellRead (refs.selector.selection.accepted.underRetained
        ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh))
      (FirstAccepted.cellRead (refs.selector.selection.selected.underRetained
        ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh)) from rfl]
  rw [MeasurementCells.liftInput_product, lifted_write_read, lifted_write_read]
  rfl

/-- Allocation of all measured readouts preserves every structural caller key. -/
lemma observation_input_keys {ctx : RuntimeCtx .quantum} (width : Nat)
    {shape : CShape} (input : CInputRef ctx shape) :
    (CapacityObservation.liftInput ctx width input).storageKeys = input.storageKeys := by
  rw [CapacityObservation.liftInput, MeasurementCells.liftInput_storageKeys,
    CInputRef.storageKeys_underRetained]

/-- Allocation of all measured readouts preserves the identity of every old write. -/
lemma observation_write_key {ctx : RuntimeCtx .quantum} (width : Nat)
    {shape : CShape} (output : CWriteRef ctx shape) :
    (CapacityObservation.liftWrite ctx width output).key = output.key :=
  MeasurementCells.liftWrite_key 2 _ (2 * width)

/-- Relative placement of the actual persistent writes and the stored original modulus. -/
structure FeedbackFrame {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width) :
    Prop where
  resultModulus : refs.result.key ∉ modulus.storageKeys
  resultSelector : refs.result.key ∉ (selectorInput refs).storageKeys
  acceptedModulus : refs.selector.selection.accepted.key ∉ modulus.storageKeys
  selectedModulus : refs.selector.selection.selected.key ∉ modulus.storageKeys
  unpackedModulus : refs.selector.unpacked.key ∉ modulus.storageKeys
  distinct : Optional.Separation refs.selector

/-- The live original input and persistent cells retain their separation after real readout. -/
lemma liftFeedback_frame {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (refs : FeedbackRefs ctx width)
    (frame : FeedbackFrame modulus refs) :
    FeedbackFrame (CapacityObservation.liftInput ctx width modulus) (liftFeedback refs) := by
  constructor
  · simpa only [liftFeedback, observation_write_key, observation_input_keys] using
      frame.resultModulus
  · rw [← liftInput_selectorInput, observation_input_keys]
    simpa only [liftFeedback, observation_write_key] using frame.resultSelector
  · simpa only [liftFeedback, observation_write_key, observation_input_keys] using
      frame.acceptedModulus
  · simpa only [liftFeedback, observation_write_key, observation_input_keys] using
      frame.selectedModulus
  · simpa only [liftFeedback, observation_write_key, observation_input_keys] using
      frame.unpackedModulus
  · exact ⟨by simpa only [liftFeedback, observation_write_key] using
      frame.distinct.acceptedNeSelected,
      by simpa only [liftFeedback, observation_write_key] using frame.distinct.acceptedNeUnpacked,
      by simpa only [liftFeedback, observation_write_key] using frame.distinct.selectedNeUnpacked⟩

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) (refs : FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private abbrev Readout (ctx : RuntimeCtx .quantum) (width : Nat) :=
  CapacityObservation.post ctx width

private abbrev recoverActual : Circuit (CapacityQuery.model width) (Readout ctx width)
    (Readout ctx width) :=
  recover (CapacityObservation.liftInput ctx width modulus)
    (CapacityObservation.liftInput ctx width (FirstAccepted.cellRead parameter))
    (FirstAccepted.cellRead (CapacityObservation.phaseRef ctx width))
    (liftFeedback refs).result

private abbrev feedbackRecord (store : Store (Readout ctx width)) :=
  Optional.step (model := CapacityQuery.model width)
    (FirstAccepted.cellRead (liftFeedback refs).result) (liftFeedback refs).selector store

/-- The full actual attempt observes the true deterministic recovery and paid feedback record. -/
lemma attempt_reference
    (environment : (CapacityQuery.model width).Environment)
    (record : Store (Readout ctx width) → Store (Readout ctx width) ×
      (recoverActual modulus parameter refs).Path)
    (law : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (Readout ctx width) Reference ((CapacityQuery.model width).HiddenState ×
        History)), (recoverActual modulus parameter refs).execute environment Reference state =
        state.mapClassical (fun entry =>
          let actual := record entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : Store (Readout ctx width) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((attempt modulus sample parameter refs wires).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
    ExecutionState.referenceFiberSum
      ((CapacityObservation.code ctx width wires modulus sample parameter).execute
        environment Reference state)
      (fun entry _ => weight (feedbackRecord refs (record entry.1).1).1) left right := by
  let observed := CapacityObservation.code ctx width wires modulus sample parameter
  let completed := complete modulus sample parameter refs.result wires
  let recovery := recoverActual modulus parameter refs
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) completed
    (feedback refs) state weight left right).trans ?_
  rw [feedback, Optional.into_execute, ExecutionState.referenceFiberSum_mapClassical]
  refine (complete_reference modulus sample parameter refs.result wires
    (environment := environment) state (fun store => weight (feedbackRecord refs store).1)
    left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) observed recovery
    state (fun store => weight (feedbackRecord refs store).1) left right).trans ?_
  rw [law, ExecutionState.referenceFiberSum_mapClassical]

/-- The actual deterministic continuation pushes the measured PMF to the final readout. -/
lemma attempt_readoutPMF {Value : Type} [Finite Value]
    (environment : (CapacityQuery.model width).Environment)
    (record : Store (Readout ctx width) → Store (Readout ctx width) ×
      (recoverActual modulus parameter refs).Path)
    (law : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (Readout ctx width) Reference ((CapacityQuery.model width).HiddenState ×
        History)), (recoverActual modulus parameter refs).execute environment Reference state =
        state.mapClassical (fun entry =>
          let actual := record entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (normalized : state.IsNormalized) (read : Store (Readout ctx width) → Value) :
    let actual := attempt modulus sample parameter refs wires
    let observed := CapacityObservation.code ctx width wires modulus sample parameter
    ((actual.execute environment Reference state).toPMF
      ((actual.execute_mass environment Reference state).trans normalized)).map
        (fun entry => read entry.1) =
      ((observed.execute environment Reference state).toPMF
        ((observed.execute_mass environment Reference state).trans normalized)).map
        (fun entry => read (feedbackRecord refs (record entry.1).1).1) := by
  let observed := CapacityObservation.code ctx width wires modulus sample parameter
  let observedState := observed.execute environment Reference state
  let actual := attempt modulus sample parameter refs wires
  let after := actual.execute environment Reference state
  have observedNormalized : observedState.IsNormalized :=
    (observed.execute_mass environment Reference state).trans normalized
  have afterNormalized : after.IsNormalized :=
    (actual.execute_mass environment Reference state).trans normalized
  apply ExecutionState.toPMF_map_eq_bind_of_referenceFiberSum observedState after
    observedNormalized afterNormalized (fun entry => read entry.1)
    (fun entry => PMF.pure (read (feedbackRecord refs (record entry.1).1).1))
  intro value left right
  refine (attempt_reference modulus sample parameter refs wires environment record law state
    (fun store => if read store = value then 1 else 0) left right).trans ?_
  apply congrArg (fun weight => ExecutionState.referenceFiberSum observedState weight left right)
  funext entry basis
  by_cases same : read (feedbackRecord refs (record entry.1).1).1 = value
  · simp [PMF.pure_apply, same]
  · simp [PMF.pure_apply, same, Ne.symm same]

private lemma feedback_seeded (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Readout ctx width) Reference ((CapacityQuery.model width).HiddenState ×
      History)) (seeded : BasisSeeded.Holds (Readout ctx width).quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (Readout ctx width).quantumLayout.zeroLabel
      ((feedback refs).execute environment Reference state) := by
  let seed := (Readout ctx width).quantumLayout.zeroLabel
  let result := (feedback refs).execute environment Reference state
  intro store left right leftRef rightRef
  by_cases atSeed : left = seed ∧ right = seed
  · obtain ⟨rfl, rfl⟩ := atSeed
    exact (ite_eq_left ⟨rfl, rfl⟩).symm
  · refine Eq.trans ?_ (ite_eq_right atSeed).symm
    have passed := BasisSeeded.mapStore_entry_zero state
      (fun before => (feedbackRecord refs before).1)
      (fun entry => (entry.2.1, (entry.2.2, (feedbackRecord refs entry.1).2)))
      store (left, leftRef) (right, rightRef)
      (BasisSeeded.outside_entry seed state seeded left right leftRef rightRef atSeed)
    have equation : result =
        @ExecutionState.mapClassical _ _ _ _ (Register.prod (Readout ctx width).register Reference)
          (@instDecidableEqProd (Store (Readout ctx width))
            ((CapacityQuery.model width).HiddenState × (History × (feedback refs).Path))
            (Classical.decEq _) (Classical.decEq _)) state
          (fun entry => ((feedbackRecord refs entry.1).1,
            (entry.2.1, (entry.2.2, (feedbackRecord refs entry.1).2)))) :=
      (Optional.into_execute (model := CapacityQuery.model width) (environment := environment)
        (FirstAccepted.cellRead (liftFeedback refs).result) (liftFeedback refs).selector
        Reference state).trans (ExecutionState.executionState_mapClassical_congr state rfl)
    have grouped := congrArg
      (fun after : State (Readout ctx width) Reference
        ((CapacityQuery.model width).HiddenState × (History × (feedback refs).Path)) =>
        (((after.mapClassical fun entry => entry.1).block store).matrix)
          (left, leftRef) (right, rightRef))
      equation
    exact (congrArg
      (fun matrix : HilbertOperator (Register.prod (Readout ctx width).register Reference) =>
        matrix (left, leftRef) (right, rightRef))
      (BasisSeeded.store_matrix result store)).symm.trans
      (grouped.trans passed)

/-- The real reset restores the entire bank, and fixed classical feedback cannot disturb it. -/
lemma attempt_seeded (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)) :
    BasisSeeded.Holds (Readout ctx width).quantumLayout.zeroLabel
      ((attempt modulus sample parameter refs wires).execute environment Reference state) :=
  BasisSeeded.seq (complete modulus sample parameter refs.result wires) (feedback refs)
    environment _ state (feedback_seeded refs environment _
      (complete_seeded modulus sample parameter refs.result wires state))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRound
