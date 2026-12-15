/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.PositiveReference
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Completed.Empty
import all QuantumAlg.Core.Execution.Borrowed.First

/-!
# Original source distribution of the same complete borrowed run

The first actual admitted batch and the chronological real retry range
retain the original complete source factor law. The empty schedule
allocates only its optional result cell.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] Native.Batch.Slots.samples LatticeCandidateScan.offsets

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (input : Input N)

/-- Retagging the incoming record preserves its actual borrowed-input admission. -/
private lemma enteredBorrowed_admitted {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
    ∀ entry, 0 < (entered.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N := by
  intro entered entry present
  obtain ⟨old, recorded, active⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
    original.state (fun item => (item.1, (item.2, item.1))) entry).mp present
  have same := congrArg (fun record => record.1.read (borrowedModulus base N)) recorded
  exact (congrArg CShape.Value.toNat same.symm).trans (admitted old active)

/-- Zero batches return the actual empty cell for any modulus and normalized input. -/
lemma borrowedRun_zero_outputDistribution {Reference : Register}
    (environment : (model N).Environment)
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference) :
    (borrowedRun base noQuantum N 0).outputDistribution environment original =
      PMF.pure CShape.Value.optionNone :=
  Retry.Finite.zeroAlgorithm_outputDistribution (environment := environment)
    (borrowedContext base N) N original

/-- The actual borrowed-modulus endpoint has the original source distribution at every count. -/
lemma borrowedRun_sourceDistribution (count : Nat) {Reference : Register}
    (original : OracleInput (model N).classicalOracles (borrowedContext base N) Reference)
    (admitted : count ≠ 0 → ∀ entry, 0 < (original.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    (borrowedRun base noQuantum N count).outputDistribution (sourceEnvironment input) original =
      Retry.Finite.AllKeys.sourceDistribution input count := by
  cases count with
  | zero =>
      exact Retry.Finite.zeroAlgorithm_sourceDistribution (borrowedContext base N) N input original
  | succ laterCount =>
      let actual := borrowedRun base noQuantum N (laterCount + 1)
      let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
      have normalized := original.state.mapClassical_normalized original.normalized
        (fun entry => (entry.1, (entry.2, entry.1)))
      have supported := enteredBorrowed_admitted base N original (admitted (Nat.succ_ne_zero _))
      apply ExecutionState.toPMF_map_eq_of_referenceFiberSum entered
        (actual.code.execute (sourceEnvironment input) Reference entered) normalized
        ((actual.code.execute_mass (sourceEnvironment input) Reference entered).trans normalized)
        (fun entry => actual.output.eval entry.1) (Retry.Finite.AllKeys.sourceDistribution input
          (laterCount + 1))
      intro selected left right
      exact (storedPositive_reference (borrowedContext base N)
        (borrowedContext_empty base noQuantum N) N (borrowedModulus base N) input
        (firstBorrowed_head base N) laterCount entered normalized supported
        (fun value => if value = selected then 1 else 0) left right).trans
        (congrArg (fun scalar : ℂ =>
          ExecutionState.referenceFiberSum entered (fun _ _ => scalar) left right)
          (PMF.sum_toReal_indicator _ selected))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
