/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Frame
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Sample.Separation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Frame.Slots
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Frame

/-!
# Supported operands persist throughout the original batch

The caller's borrowed modulus and original sampled parameter avoid all measured,
working and copied destinations. Paid reset, native observations and copies
therefore establish the same local admission for each subsequent actual record.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Declared.Batch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private def retainedParameter : CInputRef (Batch.context base noQuantum N) (ParameterShape N) :=
  .storage (parameterRef base noQuantum N).toCStorageRef

/-- The original sampler and real borrowed modulus provide the local batch admission. -/
def batchAdmitted (store : Store (Batch.context base noQuantum N)) : Prop :=
  (store.read (bankModulus base noQuantum N modulus)).toNat = N ∧
    ∃ sample : Fin (2 ^ residueSamplingBits N),
      store.read (retainedParameter base noQuantum N) = parameterValue input sample

private lemma batchAdmitted_values (store : Store (Batch.context base noQuantum N)) :
    batchAdmitted base noQuantum N modulus input store ↔
      (store.read (bankModulus base noQuantum N modulus)).toNat = N ∧
        ∃ sample : Fin (2 ^ residueSamplingBits N),
          store.read (retainedParameter base noQuantum N) = parameterValue input sample := Iff.rfl

private lemma sampleAdmitted_batch (store : Store (Batch.context base noQuantum N)) :
    sampleAdmitted (storageContext base N) (storage_empty base noQuantum N) N
      (storageModulus base N modulus) (parameter base N) input store ↔
        batchAdmitted base noQuantum N modulus input store := by
  simp only [batchAdmitted, sampleAdmitted, liveModulus, liveParameter, validInputs,
    parameter_read base noQuantum N, retainedParameter]
  rfl

private lemma packed_admission (store : Store (Batch.context base noQuantum N))
    (basis : (Batch.context base noQuantum N).register.Index) :
    batchAdmitted base noQuantum N modulus input
      ((measuredStore (storageContext base N) (storage_empty base noQuantum N) N store
        basis).applyOp (packing (storageContext base N) (storage_empty base noQuantum N) N)) ↔
      batchAdmitted base noQuantum N modulus input store := by
  let packed : Store (Batch.context base noQuantum N) :=
    (measuredStore (storageContext base N) (storage_empty base noQuantum N) N store basis).applyOp
      (packing (storageContext base N) (storage_empty base noQuantum N) N)
  have modulusFrame := Declared.measured_packed_frame (storageContext base N)
    (storage_empty base noQuantum N) N (bankModulus base noQuantum N modulus)
    (caller_measured_separated base noQuantum N modulus)
    (caller_working_separated base noQuantum N modulus) store basis
  have parameterFrame := Declared.measured_packed_frame (storageContext base N)
    (storage_empty base noQuantum N) N (retainedParameter base noQuantum N)
    (parameter_measured_separate base noQuantum N)
    (parameter_working_separate base noQuantum N) store basis
  refine (batchAdmitted_values base noQuantum N modulus input packed).trans ?_
  refine Iff.trans ?_ (batchAdmitted_values base noQuantum N modulus input store).symm
  have modulusKeeps : packed.read (bankModulus base noQuantum N modulus) =
      store.read (bankModulus base noQuantum N modulus) := modulusFrame
  have parameterKeeps : packed.read (retainedParameter base noQuantum N) =
      store.read (retainedParameter base noQuantum N) := parameterFrame
  rw [modulusKeeps, parameterKeeps]

private lemma member_packing_preserved (store : Store (Batch.context base noQuantum N))
    (basis : (Batch.context base noQuantum N).register.Index) :
    sampleAdmitted (storageContext base N) (storage_empty base noQuantum N) N
      (storageModulus base N modulus) (parameter base N) input
        ((measuredStore (storageContext base N) (storage_empty base noQuantum N) N store
          basis).applyOp (packing (storageContext base N) (storage_empty base noQuantum N) N)) ↔
      sampleAdmitted (storageContext base N) (storage_empty base noQuantum N) N
        (storageModulus base N modulus) (parameter base N) input store := by
  let packed : Store (Batch.context base noQuantum N) :=
    (measuredStore (storageContext base N) (storage_empty base noQuantum N) N store basis).applyOp
      (packing (storageContext base N) (storage_empty base noQuantum N) N)
  exact (sampleAdmitted_batch base noQuantum N modulus input packed).trans
    ((packed_admission base noQuantum N modulus input store basis).trans
      (sampleAdmitted_batch base noQuantum N modulus input store).symm)

private lemma copied_admission (index : Fin 16) (store : Store (Batch.context base noQuantum N)) :
    batchAdmitted base noQuantum N modulus input (copyStep base noQuantum N index store).1 ↔
      batchAdmitted base noQuantum N modulus input store := by
  simp only [batchAdmitted_values]
  have modulusFrame := copy_frame base noQuantum N index (bankModulus base noQuantum N modulus)
    (caller_slot_separated base noQuantum N modulus index) store
  have parameterFrame := copy_frame base noQuantum N index (retainedParameter base noQuantum N)
    (by
      intro same
      exact terminal_parameter_ne base noQuantum N index (List.mem_singleton.mp same)) store
  rw [modulusFrame, parameterFrame]

/-- Copying a measured word preserves the same admitted inputs on the actual sequence. -/
private lemma thenCopy_admitted (index : Fin 16)
    (first : Circuit (model N) (Batch.context base noQuantum N) (Batch.context base noQuantum N))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < ((first.execute (sourceEnvironment input) Reference state).block
      entry).mass → batchAdmitted base noQuantum N modulus input entry.1) :
    ∀ entry, 0 < (((first.seq (copy base noQuantum N index)).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1 := by
  classical
  let environment := sourceEnvironment input
  let observed := fun store => if batchAdmitted base noQuantum N modulus input store
    then (0 : ℂ) else 1
  refine ExecutionState.supported_of_reference_zero
    ((first.seq (copy base noQuantum N index)).execute environment Reference state)
    (fun entry => batchAdmitted base noQuantum N modulus input entry.1) ?_
  intro left right
  refine (Circuit.referenceFiberSum_execute_seq first (copy base noQuantum N index)
    environment state observed left right).trans ?_
  rw [copy_execute (environment := environment), ExecutionState.referenceFiberSum_mapClassical]
  simp only [observed, copied_admission]
  exact ExecutionState.referenceFiberSum_bad_eq_zero
    (first.execute environment Reference state)
    (fun entry => batchAdmitted base noQuantum N modulus input entry.1) supported left right

/-- The actual first sample keeps the same borrowed modulus and drawn parameter. -/
lemma batchFirstSample_admitted {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1) :
    ∀ entry, 0 < (((batchFirstSample base noQuantum N modulus).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1 := by
  let body := sampleBody (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N)
  have afterBody := sampleBody_admitted (storageContext base N)
    (storage_empty base noQuantum N) N (storageModulus base N modulus) (parameter base N) input
    state (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mpr
      (supported entry positive)) (member_packing_preserved base noQuantum N modulus input)
  exact thenCopy_admitted base noQuantum N modulus input 0 body state
    (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mp
      (afterBody entry positive))

/-- The next actual reused and copied sample retains the same admitted Store operands. -/
lemma batchReusedSample_admitted (index : Fin 16)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Batch.context base noQuantum N) Reference ((model N).HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1) :
    ∀ entry, 0 < (((batchReusedSample base noQuantum N modulus index).execute
      (sourceEnvironment input) Reference state).block entry).mass →
      batchAdmitted base noQuantum N modulus input entry.1 := by
  classical
  let environment := sourceEnvironment input
  let reset := resetBank (storageContext base N) (storage_empty base noQuantum N) N
  let body := sampleBody (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N)
  let advanced := reset.execute environment Reference state
  let sampled := body.execute environment Reference advanced
  let observed := fun store => if batchAdmitted base noQuantum N modulus input store
    then (0 : ℂ) else 1
  have afterReset := reset_admitted (storageContext base N) (storage_empty base noQuantum N) N
    (storageModulus base N modulus) (parameter base N) input state
    (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mpr
      (supported entry positive))
  have afterBody := sampleBody_admitted (storageContext base N)
    (storage_empty base noQuantum N) N (storageModulus base N modulus) (parameter base N) input
    advanced afterReset (member_packing_preserved base noQuantum N modulus input)
  have afterReuse := ExecutionState.supported_of_reference_zero
    ((reset.seq body).execute environment Reference state)
    (fun entry => batchAdmitted base noQuantum N modulus input entry.1) (by
      intro left right
      exact (Circuit.referenceFiberSum_execute_seq reset body environment state
        observed left right).trans
        (ExecutionState.referenceFiberSum_bad_eq_zero sampled
          (fun entry => batchAdmitted base noQuantum N modulus input entry.1)
          (fun entry positive => (sampleAdmitted_batch base noQuantum N modulus input entry.1).mp
            (afterBody entry positive)) left right))
  exact thenCopy_admitted base noQuantum N modulus input index (reset.seq body) state afterReuse

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
