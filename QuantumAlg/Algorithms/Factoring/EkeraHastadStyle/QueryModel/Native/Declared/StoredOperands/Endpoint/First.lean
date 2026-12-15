/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Transition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.Probability
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.Admission

/-!
# First actual allocated and selected borrowed-modulus factor

The initial retained selector still begins empty. Its original allocation
record carries every admitted caller modulus to the real initial batch.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

/-- The first actual allocated batch, recovery and selection has exactly the
complete source law, with the initially empty selector accepting its result. -/
lemma firstSelected_reference
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((firstSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1))
      left right =
    ExecutionState.referenceFiberSum state
      (fun _ _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (Batch.SourceRecovery.packedValue output))
      left right := by
  let allocate := Native.Retry.Slots.allocate (model := model N) base (modulusBits N)
  let recovery := initialBatch (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus)
  let entered := allocate.execute (sourceEnvironment input) Reference state
  let recoveredState := recovery.execute (sourceEnvironment input) Reference entered
  let observe := fun store : Store (Retry.context base noQuantum N) =>
    weight (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection store)
  have selected := Retry.select_reference (environment := sourceEnvironment input) base noQuantum N
    recoveredState
    weight left right
  have kept := Retry.Slots.allocate_admitted (model := model N) base (modulusBits N) modulus
    (fun word => word.toNat = N) (sourceEnvironment input) state admitted
  have recovered := initialBatch_caller_reference
    (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus) input (Retry.originalSelectionInput base N) entered
    ((allocate.execute_mass (sourceEnvironment input) Reference state).trans normalized) kept
    (fun old factor => weight (Optional.retainValue (CShape.packOption old) factor))
    left right
  rw [Retry.caller_selectionInput base noQuantum N] at recovered
  have initialized := Retry.allocation_selected_reference (environment := sourceEnvironment input)
    base N state
    (fun previous => ∑ output : (Batch.resultShape N).Value,
      ((Batch.sourceDistribution input output).toReal : ℂ) *
        weight (Optional.retainValue previous (Batch.SourceRecovery.packedValue output)))
    left right
  have result := (Circuit.referenceFiberSum_execute_seq allocate
    (recovery.seq (Retry.select base noQuantum N)) (sourceEnvironment input) state observe left
      right).trans
      ((Circuit.referenceFiberSum_execute_seq recovery (Retry.select base noQuantum N)
        (sourceEnvironment input) entered observe left right).trans
        (selected.trans (recovered.trans initialized)))
  refine result.trans ?_
  apply congrArg
    (fun scalar : ℂ => ExecutionState.referenceFiberSum state
      (fun _ _ => scalar) left right)
  apply Finset.sum_congr rfl
  intro output _
  simp only [Optional.retainValue]

/-- Both actual first completed reads have the original complete fresh factor law. -/
lemma firstCompleted_reads_reference
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    let completed := (firstCompleted base noQuantum N modulus).execute (sourceEnvironment input)
      Reference state
    let source := ExecutionState.referenceFiberSum state
      (fun _ _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (Batch.SourceRecovery.packedValue output)) left right
    ExecutionState.referenceFiberSum completed
        (fun entry _ => weight (entry.1.read
          (.storage (Retry.factorRef base noQuantum N).toCStorageRef))) left right = source ∧
      ExecutionState.referenceFiberSum completed
        (fun entry _ => weight (Optional.selectedValue
          (Retry.selectionRefs base noQuantum N).selection entry.1)) left right = source := by
  let environment := sourceEnvironment input
  let first := firstSelected base noQuantum N modulus
  let pack := Retry.pack base noQuantum N
  let reset := finalReset base noQuantum N
  let packed := (first.seq pack).execute environment Reference state
  let selected := first.execute environment Reference state
  let factorWeight : Store (Retry.context base noQuantum N) → ℂ :=
    fun store => weight (store.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef))
  let selectedWeight : Store (Retry.context base noQuantum N) → ℂ :=
    fun store => weight (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection
      store)
  have throughReset (observe : Store (Retry.context base noQuantum N) → ℂ) :=
    (Circuit.referenceFiberSum_execute_seq (first.seq pack) reset environment state observe
      left right).trans
      (Retry.Finite.Cleanup.reset_reference (environment := environment) base noQuantum N
        packed observe left right)
  have observed := firstSelected_reference base noQuantum N modulus input state normalized
    admitted weight left right
  constructor
  · exact (throughReset factorWeight).trans
      ((Circuit.referenceFiberSum_execute_seq first pack environment state factorWeight
        left right).trans ((Retry.pack_reference base noQuantum N selected weight
          left right).trans observed))
  · exact (throughReset selectedWeight).trans
      ((Circuit.referenceFiberSum_execute_seq first pack environment state selectedWeight
        left right).trans ((Retry.Finite.Cleanup.pack_selected_reference
          (environment := environment) base noQuantum N selected weight left right).trans observed))


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
