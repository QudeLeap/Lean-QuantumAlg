/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.PositiveLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Probability.Output.Formula

/-!
# Exact output law of the runtime modulus RSA program

The ordinary algorithm output reads the actual final factor cell. Its trace
distribution follows from the original finite-retry kernel on any incoming
Reference and the live caller modulus.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open Program.Probability (Factor)
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N)

private lemma batchKeys_include (ctx : RuntimeCtx .quantum) (count : Nat)
    {key : StorageKey} (present : key ∈ ctx.keys) :
    key ∈ (Recycling.ClassicalFrame.batches N ctx count).keys := by
  induction count generalizing ctx with
  | zero => exact present
  | succ count previous =>
      exact previous (Recycling.ClassicalFrame.batch ctx N)
        (Recycling.ClassicalFrame.batch_keys_include ctx N present)

private lemma selectedRead_observer (count : Nat) (weight : Factor N → ℂ) :
    OriginalObserver base N count
      (fun store => weight (Program.Probability.selectedRead (operandContext base N) N count store))
    := by
  intro left right agrees
  let ctx := operandContext base N
  let selected := Recycling.ClassicalFrame.selectedRef ctx N count
  have fresh : selected.key ∉ ctx.keys := by
    intro present
    exact (Recycling.ClassicalFrame.batches N ctx count).canonicalFreshKey_fresh
      (batchKeys_include N ctx count present)
  exact congrArg weight (originalReadsAgree_fresh base N count agrees selected fresh)

/-- The actual result observer keeps both coordinates of the incoming Reference. -/
lemma positive_output_reference (laterCount : Nat) (environment : Model.Environment)
    {Reference : Register}
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Factor N → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((positiveRun base noQuantum N modulus input laterCount).execute
          environment Reference state)
        (fun entry _ =>
          weight ((positiveRun base noQuantum N modulus input laterCount).output.eval entry.1))
        left right =
      ExecutionState.referenceFiberSum state
        (fun _ _ => ∑ output : Factor N,
          ((Program.Probability.outputDistribution input (laterCount + 1) output).toReal : ℂ) *
            weight output) left right := by
  let run := positiveRun base noQuantum N modulus input laterCount
  let count := laterCount + 1
  let ready := bankContext base noQuantum N count
  let view := callerView base noQuantum N count
  let observe := fun store => weight
    (Program.Probability.selectedRead (operandContext base N) N count store)
  let update := fun entry : Store base × Model.HiddenState => (entry.1, (entry.2, entry.1))
  let inputs := state.mapClassical update
  have supported : ∀ entry, 0 < (inputs.block entry).mass →
      (entry.1.read modulus).toNat = N := by
    intro entry positive
    obtain ⟨original, same, active⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state update entry).mp positive
    rw [← congrArg Prod.fst same]
    exact admitted original active
  have reads (entry : run.Record) : weight (run.output.eval entry.1) = observe (view entry.1) := by
    let selected := Recycling.ClassicalFrame.selectedRef (operandContext base N) N count
    exact congrArg weight ((ShortDLP.CompiledMAU.Recycling.Measured.parentTransport
      (callerContext base N count) (caller_noQuantum base noQuantum N count)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).workspaceTransport_restrict_readsAs
        entry.1 (FirstAccepted.cellRead selected))
  have observation :
      (fun entry : run.Record => fun _ : ready.register.Index => weight (run.output.eval entry.1)) =
        (fun entry _ => observe (view entry.1)) := by
    funext entry _
    exact reads entry
  change ExecutionState.referenceFiberSum (run.code.execute environment Reference inputs)
    (fun entry _ => weight (run.output.eval entry.1)) left right = _
  rw [observation]
  refine (positive_reference_kernel base noQuantum N modulus input laterCount environment inputs
    supported observe (selectedRead_observer base N count weight) left right).trans ?_
  rw [ExecutionState.referenceFiberSum_mapClassical]
  apply congrArg (fun take => ExecutionState.referenceFiberSum state take left right)
  funext entry _
  exact Program.Probability.rsaMeasuredProbability_positiveKernel_output (operandContext base N)
    N input laterCount weight (RetainedCells.pushStore base (operandShapes N) entry.1)

/-- The actual run has the original output law at every count, including the empty run. -/
lemma run_outputDistribution (count : Nat) (environment : Model.Environment)
    {Reference : Register} (initial : OracleInput Model.classicalOracles base Reference)
    (admitted : ∀ entry, 0 < (initial.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    (run base noQuantum N modulus input count).outputDistribution environment initial =
      Program.Probability.outputDistribution input count := by
  cases count with
  | zero =>
      exact (NativeRetryEmpty.run_outputDistribution (environment := environment)
        base N initial).trans (Program.Probability.outputDistribution_zero N input).symm
  | succ laterCount =>
      let actual := positiveRun base noQuantum N modulus input laterCount
      change ((actual.execute environment Reference initial.state).toPMF
        (actual.execute_normalized environment initial)).map
          (fun entry => actual.output.eval entry.1) = _
      apply ExecutionState.toPMF_map_eq_of_referenceFiberSum initial.state _ initial.normalized
        (actual.execute_normalized environment initial)
      intro selected left right
      exact (positive_output_reference base noQuantum N modulus input laterCount environment
        initial.state admitted (fun value => if value = selected then 1 else 0) left right).trans
        (congrArg (fun coefficient : ℂ =>
          ExecutionState.referenceFiberSum initial.state (fun _ _ => coefficient) left right)
          (PMF.sum_toReal_indicator (Program.Probability.outputDistribution input
            (laterCount + 1)) selected))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
