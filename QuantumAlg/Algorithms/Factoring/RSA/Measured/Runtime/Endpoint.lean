/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Borrowed.Run
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Ledger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Size.Complete
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Space
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.State
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Success
import all QuantumAlg.Core.Algorithm.Solves

/-! # Complete actual borrowed RSA execution and its independent finite-count contract -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) (N : Nat)

private abbrev Caller := borrowedContext base N
private abbrev Output := LatticeBatchRecoveryOutput.OutputShape N
private abbrev after (count : Nat) :=
  outputContext (Caller base N) (borrowedContext_empty base empty N) N count

/-- A positive workload reads the same prescribed modulus on every supported input record. -/
def admitsBorrowedModulus
    (state : ExecutionState (Store (Caller base N) × Model.HiddenState)
      (Caller base N).register) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → (entry.1.read (borrowedModulus base N)).toNat = N

omit configuration in
private lemma admitted_of_local {Reference : Register}
    (input : OracleInput .empty (Caller base N) Reference)
    (legal : admitsBorrowedModulus base N input.localState) :
    ∀ entry, 0 < (input.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N := by
  intro entry active
  apply legal entry
  simpa only [OracleInput.oracleInput_localState_block, DensityOperator.marginalLeft_mass]
    using active

/-- The witness proves key legality while executable operand values come from the borrowed word. -/
def storedAlgorithm (count : Nat) :
    Algorithm Model (Caller base N) (after base empty N count) (Output N) where
  run := borrowedRun base empty N count

/-- Every resource limit is independent of the algorithm and remains defined at zero count. -/
def storedProblem (count : Nat) :
    Problem Model (Caller base N) (after base empty N count) (Output N) where
  Witness := GoodKeyModel N
  valid := fun _ _ _ => True
  initialization := fun _ _ state => count ≠ 0 → admitsBorrowedModulus base N state
  accepts := fun _ key _ output => NativeRetrySelection.decodeFactor output ∈
    NativeBatchSuccess.accepts key
  successLB := fun _ key =>
    ⟨1 - NativeFiniteRetry.Calibration.batchFailure key.bitWidth ^ count, tsub_le_self⟩
  states := fun _ _ =>
    [stateRequirement (Caller base N) (borrowedContext_empty base empty N) N count]
  resources :=
    { events := runEventBudget N count
      resident := (Caller base N).residentSpace + runtimeSpaceLimit N count
      auxiliary := (Caller base N).auxiliarySpace + runtimeSpaceLimit N count
      codeSize := codeSizeLimit N count }
  quantumTimeLimit := if count = 0 then 0 else runOddQuantumTimeBound N count

variable {N} in
private lemma acceptance_probability (key : GoodKeyModel N) (count : Nat)
    (environment : Model.Environment) {Reference : Register}
    (input : OracleInput .empty (Caller base N) Reference)
    (admitted : ∀ entry, 0 < (input.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    ((storedAlgorithm base empty N count).relationalDistribution environment input).toOuterMeasure
      {pair | NativeRetrySelection.decodeFactor pair.2 ∈ NativeBatchSuccess.accepts key} =
    ((borrowedRun base empty N count).outputDistribution environment input).toOuterMeasure
      {value | value ≠ CShape.Value.optionNone} := by
  let run := borrowedRun base empty N count
  have projected :
      ((storedAlgorithm base empty N count).relationalDistribution environment
        input).toOuterMeasure
        {pair | NativeRetrySelection.decodeFactor pair.2 ∈ NativeBatchSuccess.accepts key} =
      (run.outputDistribution environment input).toOuterMeasure
        {value | NativeRetrySelection.decodeFactor value ∈ NativeBatchSuccess.accepts key} := by
    simp only [Algorithm.relationalDistribution, AlgorithmRun.relationalDistribution,
      AlgorithmRun.outputDistribution, storedAlgorithm, PMF.toOuterMeasure_map_apply]
    rfl
  rw [projected]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext value
  simp only [Set.mem_inter_iff]
  apply and_congr_left
  intro supported
  cases value with
  | optionNone =>
      change none ∈ NativeBatchSuccess.accepts key ↔
        (CShape.Value.optionNone : (Output N).Value) ≠ .optionNone
      simp only [NativeBatchSuccess.not_accepts_none, ne_eq, not_true_eq_false]
  | optionSome word =>
      have sound := run_some_sound (Caller base N) (borrowedContext_empty base empty N)
        (borrowedModulus base N) key.input count environment input admitted word supported
      have declared := key.semiprime.nontrivial_factor_eq_declared sound.1 sound.2.1 sound.2.2
      exact iff_of_true ((NativeBatchSuccess.accepts_some key).mpr declared)
        (by intro impossible; cases impossible)

omit configuration in
private lemma key_wide (key : GoodKeyModel N) : 5 ≤ arithmeticBits N := by
  rw [key.modulus_eq]
  exact measuredRSA_orderedKey_arithmeticWidth key.pair

omit configuration in
private lemma key_odd (key : GoodKeyModel N) : Odd N := by
  rw [key.modulus_eq]
  exact measuredRSA_orderedKey_odd key.pair

/-- All proof fields refer to the same fixed completed borrowed-input run. -/
lemma storedAlgorithm_solves (count : Nat) :
    (storedAlgorithm base empty N count).Solves (storedProblem base empty N count) := by
  let caller := Caller base N
  let noWires := borrowedContext_empty base empty N
  let modulus := borrowedModulus base N
  refine
    { success := ?_
      states := ?_
      borrowed := ?_
      events := ?_
      resident := ?_
      auxiliary := ?_
      time := ?_
      codeSize := storedRun_code_size_le caller noWires N modulus count }
  · intro environment key Reference input _ legal
    cases count with
    | zero =>
        change 1 - NativeFiniteRetry.Calibration.batchFailure key.bitWidth ^ 0 ≤ _
        simp
    | succ later =>
        have admitted := admitted_of_local base N input (legal (Nat.succ_ne_zero later))
        change 1 - NativeFiniteRetry.Calibration.batchFailure key.bitWidth ^ (later + 1) ≤
          ((storedAlgorithm base empty N (later + 1)).relationalDistribution environment
            input).toOuterMeasure
            {pair | NativeRetrySelection.decodeFactor pair.2 ∈ NativeBatchSuccess.accepts key}
        rw [acceptance_probability base empty key (later + 1) environment input admitted]
        exact run_successProbability_ge caller noWires modulus key.input (later + 1)
          environment input admitted key
  · intro environment key Reference input _ legal requirement listed
    have same := List.mem_singleton.mp listed
    subst requirement
    cases count with
    | zero => exact NativeFiniteRetry.zero_stateRequirement_holds caller N input
    | succ later =>
        exact stateRequirement_holds (environment := environment) caller noWires N modulus
          key.input (later + 1) input
          (admitted_of_local base N input (legal (Nat.succ_ne_zero later)))
  · intro environment key Reference input _ _
    exact run_restoresBorrowed (environment := environment) caller noWires N modulus
      key.input count input
  · intro environment key Reference input _ legal path supported
    cases count with
    | zero => exact (NativeRetryEmpty.code_pool caller N path).le
    | succ later =>
        exact run_supported_eventPool_le caller noWires N modulus environment key.input (later + 1)
          (key_wide N key) (key_odd N key) input.state
          (admitted_of_local base N input (legal (Nat.succ_ne_zero later))) path supported
  · intro environment key Reference input _ _ path _
    exact (run_space caller noWires N modulus key.input count path).1
  · intro environment key Reference input _ _ path _
    exact (run_space caller noWires N modulus key.input count path).2
  · intro environment key Reference input _ legal path supported
    cases count with
    | zero => exact (NativeRetryEmpty.code_depth caller N Resource.Event.quantumDuration path).le
    | succ later =>
        have actual := positive_supported_odd_time caller noWires N modulus key.input environment
          (key_wide N key) (key_odd N key) later input.state
          (admitted_of_local base N input (legal (Nat.succ_ne_zero later))) path supported
        change (positiveRun caller noWires N modulus key.input later).code.quantumTime path ≤
          (if later + 1 = 0 then 0 else runOddQuantumTimeBound N (later + 1))
        rw [ite_eq_right (Nat.succ_ne_zero later)]
        exact actual

/-- Retain the original real-target guarantee of the same native factored output. -/
def storedRealProblem (η : Real) :
    Problem Model (Caller base N) (after base empty N (NativeFiniteRetry.Calibration.retryCount η))
      (Output N) :=
  { storedProblem base empty N (NativeFiniteRetry.Calibration.retryCount η) with
    successLB := fun _ _ => ⟨1 - ENNReal.ofReal (η / 2), tsub_le_self⟩ }

/-- Exact real calibration alters only the success lower bound of the native count contract. -/
lemma storedRealAlgorithm_solves (η : Real) (positive : 0 < η) (small : η < 1) :
    (storedAlgorithm base empty N (NativeFiniteRetry.Calibration.retryCount η)).Solves
      (storedRealProblem base empty N η) := by
  let count := NativeFiniteRetry.Calibration.retryCount η
  refine { storedAlgorithm_solves base empty N count with success := ?_ }
  intro environment key Reference input _ legal
  have nonzero : count ≠ 0 :=
    Nat.ne_of_gt (NativeFiniteRetry.Calibration.realRetryCount_pos η positive small)
  have admitted := admitted_of_local base N input (legal nonzero)
  change 1 - ENNReal.ofReal (η / 2) ≤
    ((storedAlgorithm base empty N count).relationalDistribution environment input).toOuterMeasure
      {pair | NativeRetrySelection.decodeFactor pair.2 ∈ NativeBatchSuccess.accepts key}
  rw [acceptance_probability base empty key count environment input admitted]
  exact run_successProbability_ge_halfTarget (Caller base N) (borrowedContext_empty base empty N)
    (borrowedModulus base N) key.input environment input admitted key η positive


end

end QuantumAlg.Factoring.RSA.Measured.Runtime
