/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.FixedFour
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.OddTime

/-! # The actual borrowed-input twenty-by-four RSA-2048 factoring contract -/

namespace QuantumAlg.Factoring.RSA2048.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open RSA.Measured.Runtime

noncomputable section

attribute [local instance] RSA.Configuration.rsa2048

private abbrev Caller := borrowedContext
private abbrev Output := LatticeBatchRecoveryOutput.OutputShape
private abbrev After (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) (N : Nat) :=
  outputContext (Caller base N) (borrowedContext_empty base empty N) N 4

/-- Use the same chronological native run and its complete measured state. -/
def storedFixedProblem (base : RuntimeCtx .quantum) (empty : base.quantumWires = []) (N : Nat) :
    Problem Model (Caller base N) (After base empty N) (Output N) :=
  let general := storedProblem base empty N 4
  { Witness := NativeRSA2048.FixedKeyModel N
    valid := fun env key state => general.valid env key.val state
    initialization := fun env key state => general.initialization env key.val state
    accepts := fun env key => general.accepts env key.val
    successLB := fun _ _ => ⟨ENNReal.ofReal ((99 : Real) / 100), by norm_num⟩
    states := fun env key => general.states env key.val
    resources :=
      { general.resources with events := runClassicalBudget N 4 + quantumLedger }
    quantumTimeLimit := 110_026_640_794_801 }

private lemma storedFixed_relational_success (base : RuntimeCtx .quantum)
    (empty : base.quantumWires = []) (N : Nat) (environment : Model.Environment)
    {Reference : Register} (input : OracleInput .empty (Caller base N) Reference)
    (key : NativeRSA2048.FixedKeyModel N)
    (legal : ∀ entry, 0 < (input.state.block entry).mass →
      (entry.1.read (borrowedModulus base N)).toNat = N) :
    ENNReal.ofReal ((99 : Real) / 100) ≤
      ((storedAlgorithm base empty N 4).relationalDistribution environment input).toOuterMeasure
        {pair | NativeRetrySelection.decodeFactor pair.2 ∈ NativeBatchSuccess.accepts key.val} := by
  rw [acceptance_probability base empty key.val 4 environment input legal,
    borrowedRun_matches base empty N key.val.input 4]
  have source := fixedFour_success_ge_99 (borrowedContext base N)
    (borrowedContext_empty base empty N) N (borrowedModulus base N) environment input legal key
  exact source

/-- The original ninety-nine-percent floor and measured clock are proved on that completed run. -/
lemma storedFixedAlgorithm_solves (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (N : Nat) : (storedAlgorithm base empty N 4).Solves (storedFixedProblem base empty N) := by
  let caller := Caller base N
  let noQuantum := borrowedContext_empty base empty N
  let modulus := borrowedModulus base N
  have previous := storedAlgorithm_solves base empty N 4
  refine
    { success := ?_
      states := ?_
      borrowed := ?_
      events := ?_
      resident := ?_
      auxiliary := ?_
      time := ?_
      codeSize := previous.codeSize }
  · intro environment key Reference input valid initial
    have admitted := admitted_of_local base N input (initial (by decide : (4 : Nat) ≠ 0))
    change NativeRSA2048.FixedKeyModel N at key
    exact storedFixed_relational_success base empty N environment input key admitted
  · intro environment key Reference input valid initial requirement listed
    exact previous.states environment key.val Reference input valid initial requirement listed
  · intro environment key Reference input valid initial
    exact previous.borrowed environment key.val Reference input valid initial
  · intro environment key Reference input valid initial path supported
    have current := previous.events environment key.val Reference input valid initial path supported
    exact current.trans_eq
      (congrArg (runClassicalBudget N 4 + ·) (positiveQuantumBudget_eq_ledger key.widthModel))
  · intro environment key Reference input valid initial path supported
    exact previous.resident environment key.val Reference input valid initial path supported
  · intro environment key Reference input valid initial path supported
    exact previous.auxiliary environment key.val Reference input valid initial path supported
  · intro environment key Reference input _ initial path supported
    have admitted := admitted_of_local base N input (initial (by decide : (4 : Nat) ≠ 0))
    exact runtime_supported_oddTime_le caller noQuantum key.widthModel key.val.input modulus
      environment input.state admitted path supported

end

end QuantumAlg.Factoring.RSA2048.Measured.Runtime
