/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Recovery.Caller
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.Bank
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.Caller
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Selection

/-!
# Original first-success transition of one actual borrowed-modulus batch

The charged next draw, sixteen stored-operand queries and native recovery
feed the existing paid selector. The same pack and physical terminal reset
preserve its joint weighted result in every external reference entry.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

/-- The earlier borrowed modulus read under the actual full positive retry bank. -/
def retryBankModulus : CInputRef (Retry.context base noQuantum N)
    (.unsignedWord (arithmeticBits N + 1)) :=
  bankModulus (Retry.callerContext base N) (Retry.caller_empty base noQuantum N)
    N (retryModulus base N modulus)

/-- One actual paid later retry applies the canonical first-success update
to the previous selected value and one fresh complete batch recovery. -/
lemma nextSelected_reference
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (Optional.retainValue
            (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1)
            (Batch.SourceRecovery.packedValue output)))
      left right := by
  let batch := reusedBatch (Retry.callerContext base N)
    (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus)
  have split := Circuit.referenceFiberSum_execute_seq batch
    (Retry.select base noQuantum N) (sourceEnvironment input) state
    (fun store => weight
      (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection store))
    left right
  have selected := Retry.select_reference (environment := sourceEnvironment input) base noQuantum N
    (batch.execute (sourceEnvironment input) Reference state) weight left right
  have recovered := reusedBatch_caller_reference
    (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N
    (retryModulus base N modulus) input
    (Retry.originalSelectionInput base N) state normalized admitted
    (fun old factor => weight (Optional.retainValue (CShape.packOption old) factor))
    left right
  calc
    _ = ExecutionState.referenceFiberSum
        ((Retry.select base noQuantum N).execute (sourceEnvironment input) Reference (batch.execute
          (sourceEnvironment input) Reference state))
        (fun entry _ => weight
          (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1))
        left right := split
    _ = ExecutionState.referenceFiberSum (batch.execute (sourceEnvironment input) Reference state)
        (fun entry _ => weight (Optional.retainValue
          (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1)
          (entry.1.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef))))
        left right := selected
    _ = _ := by
      rw [Retry.caller_selectionInput base noQuantum N] at recovered
      exact recovered
/-- One further actually completed batch updates the retained first-success
factor with the original source law. The equality retains every reference
matrix entry and every incoming store and service-history branch, including
zero-weight branches. -/
lemma nextCompleted_factor_reference {Reference : Register} {History : Type}
    [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((nextCompleted base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight
        (entry.1.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef)))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (Optional.retainValue
            (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1)
            (Batch.SourceRecovery.packedValue output)))
      left right := by
  let observed : Store (Retry.context base noQuantum N) → ℂ :=
    fun store => weight
      (store.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef))
  let preceding := (nextSelected base noQuantum N modulus).seq
    (Retry.pack base noQuantum N)
  calc
    _ = ExecutionState.referenceFiberSum
        ((finalReset base noQuantum N).execute (sourceEnvironment input) Reference
          (preceding.execute (sourceEnvironment input) Reference state))
        (fun entry _ => observed entry.1) left right :=
      Circuit.referenceFiberSum_execute_seq preceding
        (finalReset base noQuantum N) (sourceEnvironment input) state observed left right
    _ = ExecutionState.referenceFiberSum
        (preceding.execute (sourceEnvironment input) Reference state)
        (fun entry _ => observed entry.1) left right :=
      Retry.Finite.Cleanup.reset_reference (environment := sourceEnvironment input)
        base noQuantum N
        (preceding.execute (sourceEnvironment input) Reference state) observed left right
    _ = ExecutionState.referenceFiberSum
        ((Retry.pack base noQuantum N).execute (sourceEnvironment input) Reference
          ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input)
            Reference state))
        (fun entry _ => observed entry.1) left right :=
      Circuit.referenceFiberSum_execute_seq (nextSelected base noQuantum N modulus)
        (Retry.pack base noQuantum N) (sourceEnvironment input) state observed left right
    _ = ExecutionState.referenceFiberSum
        ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
        (fun entry _ => weight (Optional.selectedValue
          (Retry.selectionRefs base noQuantum N).selection entry.1))
        left right :=
      Retry.pack_reference base noQuantum N
        ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
          weight left right
    _ = _ := nextSelected_reference base noQuantum N modulus input state normalized admitted
      weight left right

/-- The completed later batch leaves the persistent first-success selector
with the same weighted transition law. Its added pack and physical reset do
not erase the value needed by a subsequent actual batch. -/
lemma nextCompleted_selection_reference {Reference : Register} {History : Type}
    [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N)
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((nextCompleted base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
      (fun entry _ => weight (Optional.selectedValue
        (Retry.selectionRefs base noQuantum N).selection entry.1)) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ output : (Batch.resultShape N).Value,
        ((Batch.sourceDistribution input output).toReal : ℂ) *
          weight (Optional.retainValue
            (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection entry.1)
            (Batch.SourceRecovery.packedValue output)))
      left right := by
  let observed : Store (Retry.context base noQuantum N) → ℂ :=
    fun store => weight (Optional.selectedValue
      (Retry.selectionRefs base noQuantum N).selection store)
  let preceding := (nextSelected base noQuantum N modulus).seq
    (Retry.pack base noQuantum N)
  calc
    _ = ExecutionState.referenceFiberSum
        ((finalReset base noQuantum N).execute (sourceEnvironment input) Reference
          (preceding.execute (sourceEnvironment input) Reference state))
        (fun entry _ => observed entry.1) left right :=
      Circuit.referenceFiberSum_execute_seq preceding
        (finalReset base noQuantum N) (sourceEnvironment input) state observed left right
    _ = ExecutionState.referenceFiberSum
        (preceding.execute (sourceEnvironment input) Reference state)
        (fun entry _ => observed entry.1) left right :=
      Retry.Finite.Cleanup.reset_reference (environment := sourceEnvironment input)
        base noQuantum N
        (preceding.execute (sourceEnvironment input) Reference state) observed left right
    _ = ExecutionState.referenceFiberSum
        ((Retry.pack base noQuantum N).execute (sourceEnvironment input) Reference
          ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input)
            Reference state))
        (fun entry _ => observed entry.1) left right :=
      Circuit.referenceFiberSum_execute_seq (nextSelected base noQuantum N modulus)
        (Retry.pack base noQuantum N) (sourceEnvironment input) state observed left right
    _ = ExecutionState.referenceFiberSum
        ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
        (fun entry _ => observed entry.1) left right :=
      Retry.Finite.Cleanup.pack_selected_reference (environment := sourceEnvironment input)
        base noQuantum N
        ((nextSelected base noQuantum N modulus).execute (sourceEnvironment input) Reference state)
          weight left right
    _ = _ := nextSelected_reference base noQuantum N modulus input state normalized admitted
      weight left right
end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
