/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Reference
import all QuantumAlg.Core.Execution.State.Readout
import all QuantumAlg.Core.Execution.Reference.Support

/-! # Every full native Shor output fiber retains the caller's original Reference -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput

open Execution Canonical Canonical.DeclaredSource.Runtime

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma exists_positive {width : Nat} {Reference : Register}
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference) :
    ∃ entry, 0 < (original.state.block entry).mass := by
  by_contra! absent
  have empty entry : (original.state.block entry).mass = 0 :=
    le_antisymm (absent entry) (original.state.block entry).mass_nonneg
  have normalized := original.normalized
  simp only [ExecutionState.IsNormalized, ExecutionState.mass, empty, Finset.sum_const_zero,
    zero_ne_one] at normalized

private lemma coefficient_reference {width : Nat} (positive : 0 < width) (target : Real)
    {Reference : Register} (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid (CapacityQuery.environment (bounds witness)) witness original.caller.localState)
    (value : CShape.Value (.option (.unsignedWord width))) :
    let actual := run width positive target
    let environment := CapacityQuery.environment (bounds witness)
    ∃ coefficient : ℂ, ∀ left right : Reference.Index,
      ExecutionState.referenceFiberSum (actual.execute environment Reference original.state)
        (fun entry _ => if actual.result entry = value then 1 else 0) left right =
      coefficient * original.state.referenceMarginal.matrix left right := by
  let environment := CapacityQuery.environment (bounds witness)
  let incoming := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  let count := CapacityCalibration.shorCount width target
  let actual := run width positive target
  let weight := fun output => if output = value then (1 : ℂ) else 0
  obtain ⟨earlier, pullback⟩ := CapacityMachine.runAtCount_reference_pullback (pre width)
    (noQuantum width) width positive (modulusRef width) count (bounds witness) incoming weight
  obtain ⟨representative, present⟩ := exists_positive original
  refine ⟨earlier representative.1, fun left right => ?_⟩
  have onInput := pullback left right
  refine onInput.trans ?_
  change ExecutionState.referenceFiberSum incoming (fun entry _ => earlier entry.1)
    left right = _
  rw [show incoming = original.state.mapClassical (fun entry =>
      (entry.1, (entry.2, entry.1))) from rfl, ExecutionState.referenceFiberSum_mapClassical]
  refine (ExecutionState.referenceFiberSum_congr_on_positive original.state
    (fun entry _ => earlier entry.1) (fun _ _ => earlier representative.1)
    ?_ left right).trans (ExecutionState.referenceFiberSum_constant_eq original.state _ left right)
  intro entry hasMass basis
  exact congrArg (fun initial => earlier initial.1)
    (positive_blocks_share_label witness environment original legal entry representative
      hasMass present)

/-- The final typed frame of the actual counted stored-input run. -/
@[reducible] public def finalContext (width : Nat) (target : Real) : RuntimeCtx .quantum :=
  CapacityMachine.post (pre width) (noQuantum width) width
    (CapacityCalibration.shorCount width target)

private def bankTarget (out : RuntimeCtx .quantum) {Reference : Register}
    (original : DensityOperator Reference) : DensityOperator (out.register.prod Reference) :=
  BasisReference.target (R := out.register) out.quantumLayout.zeroLabel original

private lemma bankTarget_normalized {caller : RuntimeCtx .quantum} (out : RuntimeCtx .quantum)
    {Reference : Register} (input : Input caller Reference) :
    (bankTarget out input.state.referenceMarginal).IsNormalized :=
  BasisReference.target_normalized (R := out.register) out.quantumLayout.zeroLabel
    input.state.referenceMarginal
    ((ExecutionState.referenceMarginal_mass input.state).trans input.normalized)

private def bankPromise {caller : RuntimeCtx .quantum} (out : RuntimeCtx .quantum)
    {Reference : Register} (input : Input caller Reference) :
    StatePromise (out.register.prod Reference) :=
  .mixed (bankTarget out input.state.referenceMarginal) (bankTarget_normalized out input)

private lemma coefficient_eq_mass {register reference : Register}
    (observed : DensityOperator (register.prod reference)) (seed : register.Index)
    (input : DensityOperator reference) (normalized : input.IsNormalized) (coefficient : ℂ)
    (entries : ∀ (left right : register.Index) (leftRef rightRef : reference.Index),
      observed.matrix (left, leftRef) (right, rightRef) =
        if left = seed ∧ right = seed then coefficient * input.matrix leftRef rightRef else 0) :
    coefficient = (observed.mass : ℂ) := by
  let desired := BasisReference.target (R := register) seed input
  have scaled : observed.matrix = coefficient • desired.matrix := by
    ext ⟨left, leftRef⟩ ⟨right, rightRef⟩
    change observed.matrix (left, leftRef) (right, rightRef) =
      coefficient * (BasisReference.target (R := register) seed input).matrix
        (left, leftRef) (right, rightRef)
    rw [entries, BasisReference.target_entry]
    split_ifs <;> simp only [mul_zero]
  have normalizedTarget : desired.IsNormalized := BasisReference.target_normalized seed input
    normalized
  have targetTrace : desired.matrix.trace = 1 :=
    Complex.ext normalizedTarget desired.trace_im_eq_zero
  have observedTrace : observed.matrix.trace = coefficient := by
    rw [scaled, Matrix.trace_smul, targetTrace, smul_eq_mul, mul_one]
  exact observedTrace.symm.trans (Complex.ext rfl observed.trace_im_eq_zero)

/-- Each optional result keeps the complete zero bank jointly with the input Reference. -/
lemma run_output_mixed {width : Nat} (positive : 0 < width) (target : Real)
    {Reference : Register} (environment : (CapacityQuery.model width).Environment)
    (witness : Witness width)
    (original : OracleInput (CapacityQuery.model width).classicalOracles (pre width) Reference)
    (legal : valid environment witness original.caller.localState)
    (value : CShape.Value (.option (.unsignedWord width))) :
    let actual := run width positive target
    let post := finalContext width target
    (bankPromise post original.caller).Holds
      (((actual.finalState environment Reference original.state).mapClassical
        actual.output.eval).block value) := by
  have sameEnvironment := legal.1
  subst environment
  let actual := run width positive target
  let environment := CapacityQuery.environment (bounds witness)
  let post := finalContext width target
  let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  let executed := actual.execute environment Reference original.state
  let seed := post.quantumLayout.zeroLabel
  let observed := (executed.mapClassical actual.result).block value
  have physicalSeed : BasisSeeded.Holds seed executed :=
    CapacityMachine.runAtCount_seeded (pre width) (noQuantum width) width positive
      (modulusRef width) (CapacityCalibration.shorCount width target) environment entered
  obtain ⟨coefficient, identical⟩ := coefficient_reference positive target witness original legal
    value
  have entries (left right : post.register.Index) (leftRef rightRef : Reference.Index) :
      observed.matrix (left, leftRef) (right, rightRef) =
        if left = seed ∧ right = seed then
          coefficient * original.state.referenceMarginal.matrix leftRef rightRef else 0 := by
    refine (BasisSeeded.readout_entry seed executed physicalSeed actual.output.eval value
      left right leftRef rightRef).trans ?_
    exact congrArg (fun value => if left = seed ∧ right = seed then value else 0)
      (identical leftRef rightRef)
  have normalized : original.state.referenceMarginal.IsNormalized :=
    (ExecutionState.referenceMarginal_mass original.state).trans original.normalized
  have actualMass := coefficient_eq_mass observed seed original.state.referenceMarginal
    normalized coefficient entries
  unfold bankPromise bankTarget
  refine AlgorithmRun.basisReference_readout_of_entries actual environment original seed value
    observed.mass ?_
  intro left right leftRef rightRef
  simpa only [actualMass] using entries left right leftRef rightRef

end

end QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput
