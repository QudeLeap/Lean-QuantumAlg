/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Observed
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.ScopeLaw

/-! # The same formal borrowed-input run attains the original success threshold -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController
open Geometry (ofProblem)

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

omit [Fintype G] in
private lemma outputLaw_success (secret : Input source)
    (law : PMF (CShape.Value (.option (.unsignedWord (OrderPreparation.width source)))))
    (orderOne : source.order = 1 → law = PMF.pure (.optionSome
      (CShape.wordOfNat (OrderPreparation.width source) 0)))
    (ordersAboveOne : ∀ nontrivial : source.order ≠ 1,
      law = (calibratedSampleLaw source).map (calibratedRecoveredOutcome source nontrivial)) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      law (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)) := by
  by_cases trivial : source.order = 1
  · rw [orderOne trivial]
    let _ : NeZero source.order := ⟨source.order_ne_zero⟩
    have value : secret.secret.val = 0 := by
      have bound := ZMod.val_lt secret.secret
      omega
    rw [value, PMF.pure_apply_self, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · rw [ordersAboveOne trivial]
    exact calibrated_recovered_probability source trivial (OrderExecution.canonicalExpansion
      source) secret

private lemma canonicalScope_success (secret : Input source)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      scopedOutputLaw (ofProblem source) G (actualScope (ofProblem source) G fits)
        (proofEnvironment source) state normal
      (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)) :=
  outputLaw_success source secret
    (scopedOutputLaw (ofProblem source) G (actualScope (ofProblem source) G fits)
      (proofEnvironment source) state normal)
    (fun trivial => canonicalScope_orderOne_output_law source trivial fits state normal admitted)
    (fun nontrivial =>
      canonicalScope_output_law source nontrivial fits state normal admitted seeded)

private lemma admittedRunHistory {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    let state := runInputHistory (model := (ofProblem source).model G) input
    state.IsNormalized ∧ PositiveStores state (fun store =>
      (inputRefs (ofProblem source) G).Matches store source) := by
  refine ⟨(input.state.mapClassical_mass _).trans input.normalized, ?_⟩
  intro row live
  obtain ⟨before, identified, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff input.state
      (fun entry => (entry.1, (entry.2, entry.1))) row).mp live
  rw [← congrArg Prod.fst identified]
  exact inputAdmitted_supported source (proofEnvironment source) input admitted before supported

private lemma canonicalScope_success_mass (secret : Input source)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference (((ofProblem source).model G).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope (ofProblem source) G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      scopedOutputMass (ofProblem source) G (actualScope (ofProblem source) G fits)
        (proofEnvironment source) state
      (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)) :=
  scopedOutput_bound (ofProblem source) G (actualScope (ofProblem source) G fits)
      (proofEnvironment source) state normal
    (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val))
    (canonicalScope_success source secret fits state normal admitted seeded)

private lemma canonicalRun_scoped_mass_bound (secret : Input source)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    let started := runInputHistory (model := (ofProblem source).model G) input
    let entered := actualScopeInput (ofProblem source) G (proofEnvironment source) Reference started
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      scopedOutputMass (ofProblem source) G (actualScope (ofProblem source) G fits)
        (proofEnvironment source) entered
      (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)) := by
  let started := runInputHistory (model := (ofProblem source).model G) input
  let entered := actualScopeInput (ofProblem source) G (proofEnvironment source) Reference started
  have original := admittedRunHistory source input admitted
  have seeded := canonicalScope_input_seeded source started original.1
  have supplied := canonicalScope_input_matches source fits started original.2
  exact canonicalScope_success_mass source secret fits entered seeded.1 supplied seeded.2

/-- The original candidate is returned with probability at least two thirds by this exact run. -/
lemma run_success (secret : Input source)
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    ENNReal.ofReal ((2 : ℝ) / 3) ≤
      (run (ofProblem source) G fits).outputDistribution (proofEnvironment source)
      input
      (.optionSome (CShape.wordOfNat (OrderPreparation.width source) secret.secret.val)) := by
  let answer := CShape.Value.optionSome (CShape.wordOfNat (OrderPreparation.width source)
    secret.secret.val)
  have outside := canonical_run_scoped_mass (ofProblem source) G fits (proofEnvironment source)
    input answer
  exact (canonicalRun_scoped_mass_bound source secret fits input admitted).trans_eq outside.symm

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
