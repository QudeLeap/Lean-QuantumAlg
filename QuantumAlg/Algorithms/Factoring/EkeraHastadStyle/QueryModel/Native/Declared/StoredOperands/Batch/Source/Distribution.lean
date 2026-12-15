/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Probability
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Setup
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Redraw
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Source.Law

/-!
# The complete joint source law of the real batch samplers

Both actual samplers draw and retain their original source and parameter.
All sixteen paid physical outcomes then have the original joint conditional
law, including every separated caller and reference weight.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples callerInput

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

/-- The first physical batch retains an original caller value jointly with
its source, parameter and sixteen outcomes in every reference matrix entry. -/
lemma initialSampleBatch_caller_weighted_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : shape.Value → (resultShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum ((initialSampleBatch base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read (callerInput base noQuantum N observed))
        (entry.1.read (sourceRead base noQuantum N))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ output : (resultShape N).Value,
          ((sourceDistribution input output).toReal : ℂ) *
            weight (entry.1.read observed) output) left right := by
  let final := (initialSampleBatch base noQuantum N modulus).execute
    (sourceEnvironment input) Reference state
  let oldRead := callerInput base noQuantum N observed
  let sourceRefRead : CInputRef (Batch.context base noQuantum N)
      (.bits (residueSamplingBits N)) :=
    .storage (sourceRef base noQuantum N).toCStorageRef
  let jointOld : CInputRef (Batch.context base noQuantum N)
      (.product shape (.bits (residueSamplingBits N))) :=
    .product oldRead sourceRefRead
  have measuredFree : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        jointOld.storageKeys := by
    intro position member
    exact (List.mem_append.mp member).elim
      (caller_measured_separated base noQuantum N observed position)
      (source_measured_separate base noQuantum N position)
  have workingFree :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        jointOld.storageKeys := by
    intro member
    exact (List.mem_append.mp member).elim
      (caller_working_separated base noQuantum N observed)
      (source_working_separate base noQuantum N)
  have slotFree : ∀ index,
      (terminalRef base noQuantum N index).key ∉ jointOld.storageKeys := by
    intro index member
    exact (List.mem_append.mp member).elim
      (caller_slot_separated base noQuantum N observed index)
      (fun present => terminal_source_ne base noQuantum N index
        (List.mem_singleton.mp present))
  have expanded := congrArg
    (fun observe : (Store (Batch.context base noQuantum N) ×
        ((model N).HiddenState × (History × (initialSampleBatch base noQuantum N modulus).Path))) →
        (Batch.context base noQuantum N).register.Index → ℂ =>
      ExecutionState.referenceFiberSum final observe left right)
    (funext fun entry => funext fun _ =>
      source_read_weight base noQuantum N entry.1
        (weight (entry.1.read oldRead)))
  refine expanded.trans ((reference_sum final _ left right).trans ?_)
  have sampleLaws := Finset.sum_congr rfl
    (fun (samples : List.Vector (Fin (measurementBits N) → Bool) 16)
      (_ : samples ∈ Finset.univ) => by
      let sampleWeight := fun parameter : (ParameterShape N).Value =>
        fun old : (CShape.product shape (.bits (residueSamplingBits N))).Value =>
          weight old.first (.product old.second
            (.product parameter (.fixedVector fun index => .bits (samples.get index))))
      let setupWeight := fun old parameter source =>
        weight old (.product source
          (.product parameter (.fixedVector fun index => .bits (samples.get index)))) *
          ∏ index : Fin 16,
            Declared.sourceWeight N input parameter (samples.get index)
      have conditional := storedFirstTerminals_frame_reference base noQuantum N modulus input
        jointOld measuredFree workingFree slotFree
        ((batchSetup base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
        (batchSetup_admitted base noQuantum N modulus input state admitted)
        (batchSetup_seeded base noQuantum N modulus input state)
        sampleWeight samples.get left right
      have drawn := batchSetup_input_reference base noQuantum N modulus input observed state
        admitted setupWeight left right
      exact (Circuit.referenceFiberSum_execute_seq (environment := sourceEnvironment input)
        (batchSetup base noQuantum N modulus) (initialObservations base noQuantum N modulus)
        state (fun store => sampleWeight
          (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
          (store.read jointOld) *
            terminalIndicator base noQuantum N 16 id samples.get store)
        left right).trans (conditional.trans drawn))
  refine sampleLaws.trans ((reference_sum state _ left right).symm.trans ?_)
  apply congrArg
    (fun observe : (Store base × ((model N).HiddenState × History)) →
        base.register.Index → ℂ =>
      ExecutionState.referenceFiberSum state observe left right)
  funext entry basis
  simpa only [Declared.sourceWeight_eq_selected, sourceValue] using
    (source_moment N input (weight (entry.1.read observed)))

/-- A complete later physical batch preserves an original caller read jointly
with its new source, parameter and sixteen actual sample outcomes. -/
lemma laterSampleBatch_caller_joint_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N)
    (weight : shape.Value → (ParameterShape N).Value →
      (CShape.bits (residueSamplingBits N)).Value → ℂ)
    (outcomes : Fin 16 → Fin (measurementBits N) → Bool)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((laterSampleBatch base noQuantum N modulus).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (callerInput base noQuantum N observed))
        (entry.1.read (.storage (parameterRef base noQuantum N).toCStorageRef))
        (entry.1.read (.storage (sourceRef base noQuantum N).toCStorageRef)) *
        terminalIndicator base noQuantum N 16 id outcomes entry.1) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ value : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          (weight (entry.1.read (callerInput base noQuantum N observed))
            (parameterValue input value)
            (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits value)) *
            ∏ index : Fin 16,
              Declared.sourceWeight N input (parameterValue input value) (outcomes index)))
      left right := by
  let oldRead := callerInput base noQuantum N observed
  let sourceRefRead : CInputRef (Batch.context base noQuantum N)
      (.bits (residueSamplingBits N)) :=
    .storage (sourceRef base noQuantum N).toCStorageRef
  let jointOld : CInputRef (Batch.context base noQuantum N)
      (.product shape (.bits (residueSamplingBits N))) :=
    .product oldRead sourceRefRead
  have measuredFree : ∀ position,
      (Native.cells (storageContext base N) (storage_empty base noQuantum N) N position).key ∉
        jointOld.storageKeys := by
    intro position member
    exact (List.mem_append.mp member).elim
      (caller_measured_separated base noQuantum N observed position)
      (source_measured_separate base noQuantum N position)
  have workingFree :
      (Native.resultRef (storageContext base N) (storage_empty base noQuantum N) N).key ∉
        jointOld.storageKeys := by
    intro member
    exact (List.mem_append.mp member).elim
      (caller_working_separated base noQuantum N observed)
      (source_working_separate base noQuantum N)
  have slotFree : ∀ index,
      (terminalRef base noQuantum N index).key ∉ jointOld.storageKeys := by
    intro index member
    exact (List.mem_append.mp member).elim
      (caller_slot_separated base noQuantum N observed index)
      (fun present => terminal_source_ne base noQuantum N index
        (List.mem_singleton.mp present))
  have separated : RedrawSeparated base noQuantum N oldRead :=
    ⟨caller_source_separated base noQuantum N observed,
      caller_parameter_separated base noQuantum N observed⟩
  have split := Circuit.referenceFiberSum_execute_seq (environment := sourceEnvironment input)
    (batchRedraw base noQuantum N modulus)
    (laterObservations base noQuantum N modulus) state
    (fun store => weight (store.read oldRead)
      (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
      (store.read sourceRefRead) *
      terminalIndicator base noQuantum N 16 id outcomes store)
    left right
  have conditional := storedReusedTerminals_frame_reference base noQuantum N modulus input
    jointOld measuredFree workingFree slotFree
    ((batchRedraw base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
    (batchRedraw_admitted base noQuantum N modulus input state admitted)
    (fun parameter previous => weight previous.first parameter previous.second)
    outcomes left right
  have drawn := batchRedraw_frame_reference base noQuantum N modulus input
    oldRead separated state admitted
    (fun previous parameter source => weight previous parameter source *
      ∏ index : Fin 16, Declared.sourceWeight N input parameter (outcomes index))
    left right
  exact split.trans (conditional.trans drawn)


/-- Every later paid batch redraws one new source and all sixteen samples,
while retaining an original caller value in every reference matrix entry. -/
lemma laterSampleBatch_caller_weighted_reference
    {shape : CShape} (observed : CInputRef base shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (bankModulus base noQuantum N modulus)).toNat = N)
    (weight : shape.Value → (resultShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((laterSampleBatch base noQuantum N modulus).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight (entry.1.read (callerInput base noQuantum N observed))
        (entry.1.read (sourceRead base noQuantum N))) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ output : (resultShape N).Value,
          ((sourceDistribution input output).toReal : ℂ) *
            weight (entry.1.read (callerInput base noQuantum N observed)) output)
        left right := by
  let final := (laterSampleBatch base noQuantum N modulus).execute
    (sourceEnvironment input) Reference state
  let oldRead := callerInput base noQuantum N observed
  have expanded := congrArg
    (fun observe : (Store (Batch.context base noQuantum N) ×
        ((model N).HiddenState × (History × (laterSampleBatch base noQuantum N modulus).Path))) →
        (Batch.context base noQuantum N).register.Index → ℂ =>
      ExecutionState.referenceFiberSum final observe left right)
    (funext fun entry => funext fun _ =>
      source_read_weight base noQuantum N entry.1
        (weight (entry.1.read oldRead)))
  refine expanded.trans ((reference_sum final _ left right).trans ?_)
  have sampleLaws := Finset.sum_congr rfl
    (fun (samples : List.Vector (Fin (measurementBits N) → Bool) 16)
      (_ : samples ∈ Finset.univ) => by
      have actual := laterSampleBatch_caller_joint_reference base noQuantum N modulus input
        observed state admitted
        (fun old parameter source => weight old
          (.product source (.product parameter
            (.fixedVector fun index => .bits (samples.get index)))))
        samples.get left right
      simpa only [Declared.sourceWeight_eq_selected, sourceValue] using actual)
  refine sampleLaws.trans ((reference_sum state _ left right).symm.trans ?_)
  apply congrArg
    (fun observe : (Store (Batch.context base noQuantum N) ×
        ((model N).HiddenState × History)) →
        (Batch.context base noQuantum N).register.Index → ℂ =>
      ExecutionState.referenceFiberSum state observe left right)
  funext entry basis
  exact source_moment N input (weight (entry.1.read oldRead))


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
