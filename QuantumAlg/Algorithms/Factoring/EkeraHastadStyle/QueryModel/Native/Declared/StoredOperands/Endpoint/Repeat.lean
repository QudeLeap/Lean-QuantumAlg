/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Distribution.Moments

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Admission
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Source.Recovery
import all QuantumAlg.Util.PMF.FiniteWeights
import all QuantumAlg.Core.Execution.Borrowed.First

/-!
# The original chronological first-success law of the actual retry range

Each completed round stores the same paid optional factor in the original
readout and persistent selector. The induction carries that equality and
borrowed-modulus admission along the actual complete execution.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) {tail : CShape}
    (first : FirstBorrowedRead tail modulus) (input : Input N)

private abbrev Factor (N : Nat) := (LatticeBatchRecoveryOutput.OutputShape N).Value

private def selectedRead (store : Store (Retry.context base noQuantum N)) : Factor N :=
  Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection store

private def resultRead (store : Store (Retry.context base noQuantum N)) : Factor N :=
  store.read (.storage (Retry.factorRef base noQuantum N).toCStorageRef)

private def firstSuccessDistribution : PMF (Factor N) :=
  (sampledBatchOutputPMF input).map LatticeBatchRecoveryOutput.outputValue

private lemma selected_transition {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N)
    (weight : Factor N → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((nextCompleted base noQuantum N modulus).execute (sourceEnvironment input)
        Reference state) (fun entry _ => weight (selectedRead base noQuantum N entry.1))
      left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => ∑ factor : Factor N,
        (((firstSuccessDistribution N input) factor).toReal : ℂ) *
          weight (Optional.retainValue (selectedRead base noQuantum N entry.1) factor))
      left right := by
  refine (nextCompleted_selection_reference base noQuantum N modulus input state
    normalized admitted weight left right).trans ?_
  apply congrArg (fun observed => ExecutionState.referenceFiberSum state observed left right)
  funext entry _
  have pushed := PMF.sum_map_toReal_mul
    (Batch.sourceDistribution input) (Batch.SourceRecovery.packedValue (N := N))
    (fun factor => weight (Optional.retainValue (selectedRead base noQuantum N entry.1) factor))
  rw [Batch.SourceRecovery.sourceDistribution_map_packedValue input] at pushed
  exact pushed.symm

include first in
/-- Every actual complete later range gives the chronological first-success moment. -/
lemma storedLater_factor_reference (count : Nat)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference ((model N).HiddenState × History))
    (normalized : state.IsNormalized)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (retryBankModulus base noQuantum N modulus)).toNat = N)
    (aligned : ∀ (weight : Factor N → ℂ) (left right : Reference.Index),
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (resultRead base noQuantum N entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (selectedRead base noQuantum N entry.1)) left right)
    (weight : Factor N → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Circuit.forRange count (fun _ => nextCompleted base noQuantum N modulus)).execute
        (sourceEnvironment input) Reference state)
      (fun entry _ => weight (resultRead base noQuantum N entry.1)) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => Optional.Distribution.moment (firstSuccessDistribution N input)
        count (selectedRead base noQuantum N entry.1) weight) left right := by
  induction count generalizing History with
  | zero =>
      change ExecutionState.referenceFiberSum
        ((Circuit.id (model := model N) (Retry.context base noQuantum N)).execute
          (sourceEnvironment input) Reference state)
        (fun entry _ => weight (resultRead base noQuantum N entry.1)) left right = _
      rw [Circuit.execute_id_mapClassical (model := model N),
        ExecutionState.referenceFiberSum_mapClassical, aligned weight left right]
      simp [Optional.Distribution.moment, PMF.independentReplicateVector, apply_ite]
  | succ count ih =>
      let head := nextCompleted base noQuantum N modulus
      let tail := Circuit.forRange count (fun _ => head)
      let advanced := head.execute (sourceEnvironment input) Reference state
      have persistent weight left right :=
        (nextCompleted_factor_reference base noQuantum N modulus input state
          normalized admitted weight left right).trans
          (nextCompleted_selection_reference base noQuantum N modulus input state
            normalized admitted weight left right).symm
      have later := ih advanced
        ((head.execute_mass (sourceEnvironment input) Reference state).trans normalized)
        (nextCompleted_admitted base noQuantum N modulus first input state admitted) persistent
      have earlier := selected_transition base noQuantum N modulus input state normalized admitted
        (fun selected => Optional.Distribution.moment (firstSuccessDistribution N input)
          count selected weight) left right
      refine (Circuit.referenceFiberSum_execute_seq head tail (sourceEnvironment input) state
        (fun store => weight (resultRead base noQuantum N store)) left right).trans
        (later.trans (earlier.trans ?_))
      apply congrArg (fun observed => ExecutionState.referenceFiberSum state observed left right)
      funext entry _
      exact (Optional.Distribution.moment_succ _ count _ weight).symm

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
