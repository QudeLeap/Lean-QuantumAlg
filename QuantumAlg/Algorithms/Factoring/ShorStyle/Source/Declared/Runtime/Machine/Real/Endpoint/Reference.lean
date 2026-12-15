/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Placement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Seed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Reference
import all QuantumAlg.Core.Execution.Preparation.Observation

/-! # Store-weighted Reference observations of the actual complete capacity machine -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {width : Nat} {pre post : RuntimeCtx .quantum}

private def PullsBack (actual : Circuit (CapacityQuery.model width) pre post)
    (environment : (CapacityQuery.model width).Environment) : Prop :=
  ∀ weight : Store post → ℂ, ∃ earlier : Store pre → ℂ,
    ∀ {Reference : Register} {History : Type} [Fintype History]
      (state : State pre Reference ((CapacityQuery.model width).HiddenState × History))
      (left right : Reference.Index),
      ExecutionState.referenceFiberSum (actual.execute environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => earlier entry.1) left right

private lemma seq_pullsBack {middle : RuntimeCtx .quantum}
    {environment : (CapacityQuery.model width).Environment}
    {first : Circuit (CapacityQuery.model width) pre middle}
    {last : Circuit (CapacityQuery.model width) middle post}
    (left : PullsBack first environment) (right : PullsBack last environment) :
    PullsBack (first.seq last) environment := by
  intro weight
  obtain ⟨atMiddle, pulledLast⟩ := right weight
  obtain ⟨earlier, pulledFirst⟩ := left atMiddle
  refine ⟨earlier, ?_⟩
  intro Reference History _ state index other
  exact (Circuit.referenceFiberSum_execute_seq first last environment state weight index
    other).trans ((pulledLast (first.execute environment Reference state) index other).trans
      (pulledFirst state index other))

private lemma retain_pullsBack
    (environment : (CapacityQuery.model width).Environment) (key : StorageKey) (shape : CShape)
    (fresh : key ∉ pre.keys) :
    PullsBack (Circuit.retain (model := CapacityQuery.model width) pre key shape fresh)
      environment := by
  intro weight
  refine ⟨(fun store => weight (store.pushRetained key shape fresh)), ?_⟩
  intro Reference History _ state left right
  exact Circuit.referenceFiberSum_execute_retain key shape fresh environment state weight left right

private lemma instruction_pullsBack {shape result : CShape}
    (environment : (CapacityQuery.model width).Environment)
    (op : ClassicalOp shape result pre pre) :
    PullsBack (BitWord.instruction (execution := CapacityQuery.model width) op) environment := by
  intro weight
  refine ⟨(fun store => weight (store.applyOp op)), ?_⟩
  intro Reference History _ state left right
  rw [BitWord.bitWord_instruction_execute, ExecutionState.referenceFiberSum_mapClassical]
  rfl

private lemma prepare_pullsBack {count : Nat}
    (environment : (CapacityQuery.model width).Environment) (key : StorageKey)
    (prepared : QuantumLayout count) (fresh : key ∉ pre.keys)
    (disjoint : List.Disjoint prepared.identities pre.physicalIdx) :
    PullsBack (Circuit.prepareZero (gates := AlgorithmGate.model)
      (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
      (classicalOracles := .empty) pre key prepared fresh disjoint) environment := by
  intro weight
  refine ⟨(fun store => weight (store.pushOwnedLayout key prepared fresh disjoint)), ?_⟩
  intro Reference History _ state left right
  exact Circuit.referenceFiberSum_execute_prepareZero key prepared fresh disjoint
    environment state weight left right

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

private lemma allocated_pullsBack (n : Nat) (environment : (executionModel n).Environment) :
    PullsBack (Persistent.allocation (model := executionModel n) base n) environment := by
  let first := Circuit.retain (model := executionModel n) base base.canonicalFreshKey
    (.option (.unsignedWord (modulusBits n))) base.canonicalFreshKey_fresh
  let second := Circuit.retain (model := executionModel n) (Persistent.resultContext base n)
    (Persistent.resultContext base n).canonicalFreshKey
    (.product .bit (.unsignedWord (modulusBits n)))
    (Persistent.resultContext base n).canonicalFreshKey_fresh
  let third := Circuit.retain (model := executionModel n) (Persistent.candidateContext base n)
    (Persistent.candidateContext base n).canonicalFreshKey .bit
    (Persistent.candidateContext base n).canonicalFreshKey_fresh
  let fourth := Circuit.retain (model := executionModel n) (Persistent.acceptedContext base n)
    (Persistent.acceptedContext base n).canonicalFreshKey (.unsignedWord (modulusBits n))
    (Persistent.acceptedContext base n).canonicalFreshKey_fresh
  let fifth := Circuit.retain (model := executionModel n) (Persistent.selectedContext base n)
    (Persistent.selectedContext base n).canonicalFreshKey .bit
    (Persistent.selectedContext base n).canonicalFreshKey_fresh
  have firstLaw : PullsBack first environment :=
    retain_pullsBack environment base.canonicalFreshKey
      (.option (.unsignedWord (modulusBits n))) base.canonicalFreshKey_fresh
  have secondLaw : PullsBack second environment :=
    retain_pullsBack environment (Persistent.resultContext base n).canonicalFreshKey
      (.product .bit (.unsignedWord (modulusBits n)))
      (Persistent.resultContext base n).canonicalFreshKey_fresh
  have thirdLaw : PullsBack third environment :=
    retain_pullsBack environment (Persistent.candidateContext base n).canonicalFreshKey
      .bit (Persistent.candidateContext base n).canonicalFreshKey_fresh
  have fourthLaw : PullsBack fourth environment :=
    retain_pullsBack environment (Persistent.acceptedContext base n).canonicalFreshKey
      (.unsignedWord (modulusBits n)) (Persistent.acceptedContext base n).canonicalFreshKey_fresh
  have fifthLaw : PullsBack fifth environment :=
    retain_pullsBack environment (Persistent.selectedContext base n).canonicalFreshKey
      .bit (Persistent.selectedContext base n).canonicalFreshKey_fresh
  exact seq_pullsBack firstLaw (seq_pullsBack secondLaw
    (seq_pullsBack thirdLaw (seq_pullsBack fourthLaw fifthLaw)))

private lemma initialization_pullsBack (n : Nat) (environment : (executionModel n).Environment) :
    PullsBack (Persistent.initialization (model := executionModel n) base n) environment :=
  seq_pullsBack (allocated_pullsBack base n environment)
    (instruction_pullsBack environment (NativeFactorScan.clearAcceptedOp (Persistent.cells base n)))

private lemma sampling_preparation_pullsBack (n : Nat)
    (environment : (executionModel n).Environment) :
    PullsBack (Sampling.prepare (Persistent.context base n)
      (Initialized.noQuantumStorage base noQuantum n) n) environment := by
  let persistent := Persistent.context base n
  exact prepare_pullsBack environment persistent.canonicalFreshKey (layout n)
    persistent.canonicalFreshKey_fresh (allocationDisjoint persistent
      (Initialized.noQuantumStorage base noQuantum n) n)

private lemma readyAt_pullsBack (n k : Nat) (same : modulusBits n = k)
    (environment : (CapacityQuery.model k).Environment) :
    PullsBack (readyAt base noQuantum n k same) environment := by
  subst k
  change PullsBack (Initialized.ready base noQuantum n) environment
  exact seq_pullsBack (initialization_pullsBack base n environment)
    (sampling_preparation_pullsBack base noQuantum n environment)

private lemma zero_reference_pullback (width : Nat) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) {N : Nat}
    (bounds : RegisterBounds N width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : CShape.Value (.option (.unsignedWord width)) → ℂ)
    (left right : Reference.Index) :
    let actual := runAtCount base noQuantum width positive modulus 0
    ExecutionState.referenceFiberSum
      (actual.code.execute (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => weight (actual.output.eval entry.1)) left right =
      ExecutionState.referenceFiberSum state (fun _ _ => weight .optionNone) left right := by
  let n := CapacityZero.geometryIndex width
  let atWidth := fun k => AlgorithmRun (CapacityQuery.model k) base
    (CapacityZero.post base noQuantum width) (.option (.unsignedWord k))
  let physical : atWidth (modulusBits n) := CapacityZero.atGeometry base noQuantum n
  have transfer (k : Nat) (same : modulusBits n = k)
      (env : (CapacityQuery.model k).Environment)
      (incoming : State base Reference ((CapacityQuery.model k).HiddenState × History))
      (observe : CShape.Value (.option (.unsignedWord k)) → ℂ) :
      let actual := cast (congrArg atWidth same) physical
      ExecutionState.referenceFiberSum (actual.code.execute env Reference incoming)
        (fun entry _ => observe (actual.output.eval entry.1)) left right =
      ExecutionState.referenceFiberSum incoming (fun _ _ => observe .optionNone) left right := by
    subst k
    exact CapacityZero.atGeometry_output_reference base noQuantum n env incoming observe left right
  exact transfer width (CapacityZero.geometry_width width) (CapacityQuery.environment bounds)
    state weight

/-- Actual execution transports any optional-factor readout weight back to the caller Store. -/
lemma runAtCount_reference_pullback (width : Nat) (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat) {N : Nat}
    (bounds : RegisterBounds N width)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : CShape.Value (.option (.unsignedWord width)) → ℂ) :
    ∃ earlier : Store base → ℂ, ∀ left right : Reference.Index,
      let actual := runAtCount base noQuantum width positive modulus count
      ExecutionState.referenceFiberSum
        (actual.code.execute (CapacityQuery.environment bounds) Reference state)
        (fun entry _ => weight (actual.output.eval entry.1)) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => earlier entry.1) left right := by
  cases count with
  | zero =>
      exact ⟨fun _ => weight .optionNone,
        fun left right => zero_reference_pullback base noQuantum width positive modulus bounds
          state weight left right⟩
  | succ count =>
      let environment := CapacityQuery.environment bounds
      let actual := runAtCount base noQuantum width positive modulus (count + 1)
      let initial := ready base noQuantum width
      let started := initial.execute environment Reference state
      let positioned := liftInput base noQuantum width modulus
      let references := refs base noQuantum width
      let wires := bankWires base noQuantum width
      let loop := CapacityLoop.code positioned references wires (count + 1)
      let observe := fun store => weight (actual.output.eval store)
      have seeded := ready_seeded base noQuantum width environment state
      have frame := ready_frame base noQuantum width modulus
      obtain ⟨throughLoop, loopReference⟩ := CapacityLoop.code_reference_pullback bounds
        (count + 1) positioned references wires frame started seeded observe
      obtain ⟨earlier, readyReference⟩ := readyAt_pullsBack base noQuantum
        (CapacityZero.geometryIndex width) width (CapacityZero.geometry_width width)
        environment throughLoop
      refine ⟨earlier, fun left right => ?_⟩
      exact (Circuit.referenceFiberSum_execute_seq initial loop environment state observe left
        right).trans ((loopReference left right).trans (readyReference state left right))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
