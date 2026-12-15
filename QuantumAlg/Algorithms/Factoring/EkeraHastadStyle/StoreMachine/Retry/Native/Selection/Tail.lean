/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Layout
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Model
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Resources
import all QuantumAlg.Core.Execution.Retained.Run
import all QuantumAlg.Core.Execution.Borrowed.Preservation

/-! # The actual classical first-success tail and its complete native contract -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection

open Execution ShortDLP.CompiledMAU
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {source : RuntimeCtx .quantum} {N length : Nat}

/-- The real optional allocator reads all original factors and packs the selected result. -/
def body (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N)) :
    Circuit RuntimeRound.model (context source N) (context source N) :=
  Optional.Allocation.into (model := RuntimeRound.model)
    (fun index => liftInput source N (inputs index)) (resultRef source N)

/-- This record is supplied by the existing actual three-scope allocator. -/
def bodyStep (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (before : Store (context source N) × RuntimeRound.model.HiddenState) :
    (Store (context source N) × RuntimeRound.model.HiddenState) × (body inputs).Path :=
  Optional.Allocation.step (environment := environment) (model := RuntimeRound.model)
    (fun index => liftInput source N (inputs index)) (resultRef source N) before

private lemma body_execute
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context source N) Reference (RuntimeRound.model.HiddenState × History)) :
    (body inputs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := bodyStep (environment := environment) inputs (entry.1, entry.2.1)
      (actual.1.1, (actual.1.2, (entry.2.2, actual.2)))) := by
  unfold body bodyStep
  refine (Optional.Allocation.into_execute (environment := environment)
    (model := RuntimeRound.model)
    _ _ Reference state).trans ?_
  congr 1

/-- Retain the selected result before the complete actual optional-selection allocator. -/
def tail (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N)) :
    Circuit RuntimeRound.model source (context source N) :=
  .seq (.retain (model := RuntimeRound.model) source (resultKey source)
    (LatticeBatchRecoveryOutput.OutputShape N)
    source.canonicalFreshKey_fresh) (body inputs)

/-- The complete tail record includes actual retained allocation and every selection path. -/
def step (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (before : Store source × RuntimeRound.model.HiddenState) :
    (Store (context source N) × RuntimeRound.model.HiddenState) × (tail inputs).Path :=
  let record := bodyStep (environment := environment)
    inputs (before.1.pushRetained (resultKey source)
    (LatticeBatchRecoveryOutput.OutputShape N) source.canonicalFreshKey_fresh, before.2)
  (record.1, ((), record.2))

/-- Real allocation and selection map complete store/history/reference blocks. -/
lemma tail_execute
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N)) :
    Circuit.RetainedRecord (environment := environment)
      (tail inputs) (step (environment := environment) inputs) := by
  intro Reference History historyFinite state
  have equation := Circuit.execute_retain_seq_mapClassical (environment := environment)
    (model := RuntimeRound.model)
    source (resultKey source)
    (LatticeBatchRecoveryOutput.OutputShape N) source.canonicalFreshKey_fresh
    (body inputs) (bodyStep (environment := environment)
      inputs) (body_execute inputs) Reference state
  unfold tail step
  refine equation.trans ?_
  congr 1
  exact Subsingleton.elim _ _

/-- Independent events for every chronological option and the sole final paid pack. -/
def selectionEnvelope (N length : Nat) : ResourcePool RuntimeRound.model :=
  Optional.Allocation.eventEnvelope RuntimeRound.model (modulusBits N) length

/-- Only one optional factor is permanently added to the original chain context. -/
def outputSpace (N : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (LatticeBatchRecoveryOutput.OutputShape N)

/-- The tail owns its retained output beside the three actual lexical selection cells. -/
def tailAdditionalSpace (N : Nat) : SpacePool .quantum :=
  outputSpace N + Optional.Allocation.scratchSpace .quantum (modulusBits N)

/-- The selected output adds precisely one presence bit and one modulus-width word. -/
lemma outputSpace_bits (N : Nat) :
    outputSpace N = SpacePool.ofShape (.bits (modulusBits N + 1)) := by
  apply SpacePool.ext
  intro axis
  cases axis <;> simp [outputSpace, LatticeBatchRecoveryOutput.OutputShape, SpacePool.ofShape]
  omega

/-- Neither the retained output nor the three lexical cells introduces a quantum system. -/
lemma tailAdditionalSpace_quantum (N : Nat) (dimension : ℕ+) :
    tailAdditionalSpace N (.quantumSystems dimension) = 0 := by
  rw [tailAdditionalSpace, outputSpace_bits]
  rfl

/-- The real selected-output allocation has exactly the declared resident capacity. -/
lemma context_resident (source : RuntimeCtx .quantum) (N : Nat) :
    (context source N).residentSpace = outputSpace N + source.residentSpace :=
  RuntimeCtx.residentSpace_addRetained source (resultKey source)
    (LatticeBatchRecoveryOutput.OutputShape N) source.canonicalFreshKey_fresh

/-- The real retained result has the same precise owned auxiliary capacity. -/
lemma context_auxiliary (source : RuntimeCtx .quantum) (N : Nat) :
    (context source N).auxiliarySpace = outputSpace N + source.auxiliarySpace :=
  RuntimeCtx.auxiliarySpace_addRetained source (resultKey source)
    (LatticeBatchRecoveryOutput.OutputShape N) source.canonicalFreshKey_fresh

/-- Actual retained allocation and optional selection obey the independent native ledger. -/
lemma tail_pool_le
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (tail inputs).Path) :
    (tail inputs).resourcePool path ≤ selectionEnvelope N length :=
  Optional.Allocation.into_pool_le (model := RuntimeRound.model) _ _ path.2

/-- Every actual tail path contains at most three events per source and one final pack. -/
lemma tail_eventCount_le
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (tail inputs).Path) :
    ((tail inputs).eventTrace path).length ≤ 3 * length + 1 := by
  have bounded := Multiset.card_le_card (tail_pool_le inputs path)
  exact bounded.trans_eq
    (Optional.Allocation.eventEnvelope_card RuntimeRound.model (modulusBits N) length)

/-- The actual serial tail obeys the same unpack/copy/pack duration formula. -/
lemma tail_depth_le
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (tail inputs).Path) :
    (tail inputs).depth (fun _ => 1) path ≤ 3 * length + 1 :=
  (Nat.zero_add _).le.trans
    (Optional.Allocation.into_depth_le (model := RuntimeRound.model) _ _ path.2)

/-- Every tail resident peak includes the original source, selected output and lexical scratch. -/
lemma tail_resident_le
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (tail inputs).Path) :
    (tail inputs).peakResidentSpace path ≤ source.residentSpace + tailAdditionalSpace N := by
  unfold tail at path ⊢
  rw [Circuit.peakResidentSpace_seq]
  apply SpacePool.max_le
  · intro axis
    change max (source.residentSpace axis) (max ((context source N).residentSpace axis) 0) ≤ _
    rw [context_resident]
    change max _ (max (outputSpace N axis + source.residentSpace axis) 0) ≤
      source.residentSpace axis + (outputSpace N axis +
        Optional.Allocation.scratchSpace .quantum (modulusBits N) axis)
    omega
  · have bounded := Optional.Allocation.into_resident_le (model := RuntimeRound.model)
      (fun index => liftInput source N (inputs index)) (resultRef source N) path.2
    rw [context_resident] at bounded
    exact bounded.trans_eq (by unfold tailAdditionalSpace; ac_rfl)

/-- The same actual tail charges retained ownership and lexical auxiliary capacity once. -/
lemma tail_auxiliary_le
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (path : (tail inputs).Path) :
    (tail inputs).peakAuxiliarySpace path ≤ source.auxiliarySpace + tailAdditionalSpace N := by
  unfold tail at path ⊢
  rw [Circuit.peakAuxiliarySpace_seq]
  apply SpacePool.max_le
  · intro axis
    change max (source.auxiliarySpace axis) (max ((context source N).auxiliarySpace axis) 0) ≤ _
    rw [context_auxiliary]
    change max _ (max (outputSpace N axis + source.auxiliarySpace axis) 0) ≤
      source.auxiliarySpace axis + (outputSpace N axis +
        Optional.Allocation.scratchSpace .quantum (modulusBits N) axis)
    omega
  · have bounded := Optional.Allocation.into_auxiliary_le (model := RuntimeRound.model)
      (fun index => liftInput source N (inputs index)) (resultRef source N) path.2
    rw [context_auxiliary] at bounded
    exact bounded.trans_eq (by unfold tailAdditionalSpace; ac_rfl)

/-- The original chronological option values select their first populated entry. -/
def firstValue
    (values : (CShape.fixedVector length (LatticeBatchRecoveryOutput.OutputShape N)).Value) :
    (LatticeBatchRecoveryOutput.OutputShape N).Value :=
  (List.ofFn (fun index => values.get index)).foldl Optional.retainValue .optionNone

/-- The complete actual tail differs from retained allocation by exactly the selected write. -/
lemma tail_store
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (before : Store source) (hidden : RuntimeRound.model.HiddenState) :
    (step (environment := environment) inputs (before, hidden)).1.1 =
      (before.pushRetained (resultKey source) (LatticeBatchRecoveryOutput.OutputShape N)
        source.canonicalFreshKey_fresh).write (resultRef source N)
          (firstValue (before.read (.fixedVector inputs))) := by
  have actual := Optional.Allocation.into_store (environment := environment)
    (model := RuntimeRound.model)
    (fun index => liftInput source N (inputs index)) (resultRef source N)
    (before.pushRetained (resultKey source) (LatticeBatchRecoveryOutput.OutputShape N)
        source.canonicalFreshKey_fresh, hidden)
  have reads : (fun index =>
      (before.pushRetained (resultKey source) (LatticeBatchRecoveryOutput.OutputShape N)
        source.canonicalFreshKey_fresh).read (liftInput source N (inputs index))) =
      (fun index => before.read (inputs index)) :=
    funext (fun index => Store.read_pushRetained_underRetained before _ _ _ (inputs index))
  unfold Optional.Allocation.value at actual
  rw [reads] at actual
  exact actual

/-- The selected physical output is exactly the first success in the original source order. -/
lemma tail_output
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (before : Store source) (hidden : RuntimeRound.model.HiddenState) :
    (step (environment := environment)
      inputs (before, hidden)).1.1.read (.storage (resultRef source N).toCStorageRef) =
      firstValue (before.read (.fixedVector inputs)) := by
  rw [tail_store]
  exact Store.read_write_same _ _ _

/-- Every original structural source read survives allocation and the complete selection. -/
lemma tail_callerFrame
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (before : Store source) (hidden : RuntimeRound.model.HiddenState)
    {shape : CShape} (other : CInputRef source shape) :
    (step (environment := environment)
      inputs (before, hidden)).1.1.read (liftInput source N other) = before.read other := by
  rw [tail_store]
  exact (Store.read_write_of_not_mem_storageKeys _ _ _ _
    (result_avoids_input source N other)).trans
      (Store.read_pushRetained_underRetained before _ _ _ other)

/-- Complete retained-record preservation keeps the full joint quantum-reference marginal. -/
lemma tail_quantumMarginal
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N)) :
    Circuit.RetainedQuantumPreserved (environment := environment) (tail inputs) :=
  Circuit.RetainedRecord.quantumPreserved (environment := environment) _ _ (tail_execute inputs)

/-- Actual retained allocation and selection restore arbitrary borrowed interfaces jointly. -/
lemma tail_borrowedRestored
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State source Reference (RuntimeRound.model.HiddenState × History)) :
    (tail inputs).BorrowedRestored Reference state ((tail inputs).execute
      environment Reference state) := by
  unfold tail
  apply Circuit.borrowedRestored_seq
  · exact Circuit.borrowedRestored_retain (environment := environment)
      (model := RuntimeRound.model) _ _ _ state
  · exact Optional.Allocation.into_borrowedRestored (model := RuntimeRound.model) _ _ Reference _

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
