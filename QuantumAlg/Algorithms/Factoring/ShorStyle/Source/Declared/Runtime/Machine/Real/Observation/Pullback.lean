/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Allocated
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Draw

/-! # Store weights pulled back through the actual paid Shor sample -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private def memberWeight {N : Nat} (bounds : RegisterBounds N width)
    (parameter : CInputRef ctx (ParameterShape width)) (weight : Store (post ctx width) → ℂ)
    (store : Store (post ctx width)) : ℂ :=
  let source := DeclaredSource.evolvedState bounds (2 * width)
    (actualWord ctx width wires parameter store)
  let label := CapacityQuery.binaryIndex (post_layout_wires ctx width wires)
  ∑ basis : (post ctx width).register.Index,
    weight (packedStore ctx width wires store basis) *
      ((‖source.normalized (label basis)‖ ^ 2 : ℝ) : ℂ)

/-- The actual selected circuit and readout pull back every complete packed Store weight. -/
lemma memberReadout_reference_pullback {N : Nat} (bounds : RegisterBounds N width)
    (parameter : CInputRef ctx (ParameterShape width)) (weight : Store (post ctx width) → ℂ)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (post ctx width) Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds (post ctx width).quantumLayout.zeroLabel state)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((memberReadout ctx width wires parameter).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => weight entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => memberWeight ctx width wires bounds parameter weight entry.1)
      leftRef rightRef := by
  let selected := queryCode ctx width wires parameter
  let environment := CapacityQuery.environment bounds
  let executed := selected.execute environment Reference state
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) selected
    (readoutCode ctx width wires) state weight leftRef rightRef).trans ?_
  refine (readout_reference ctx width wires environment executed weight leftRef rightRef).trans ?_
  let pulled (original : Store (post ctx width)) (basis : (post ctx width).register.Index) :=
    weight (packedStore ctx width wires original basis)
  let originalWeight (store : Store (post ctx width)) :=
    memberWeight ctx width wires bounds parameter weight store
  refine (BasisSeeded.fiber_store_blocks executed pulled leftRef rightRef).trans ?_
  refine Eq.trans ?_ (BasisSeeded.referenceFiberSum_seed
    (post ctx width).quantumLayout.zeroLabel state seeded originalWeight leftRef rightRef).symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro original _
  unfold originalWeight memberWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro basis _
  change weight (packedStore ctx width wires original basis) *
    (((queryCode ctx width wires parameter).execute environment Reference state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix
        (basis, leftRef) (basis, rightRef) = _
  rw [query_seed_entry ctx width wires bounds parameter state seeded]
  have scalar := congrArg (fun value : ℂ => weight (packedStore ctx width wires original basis) *
    value) (source_weight ((DeclaredSource.evolvedState bounds (2 * width)
      (actualWord ctx width wires parameter original)).normalized
        (CapacityQuery.binaryIndex (post_layout_wires ctx width wires) basis))
      ((state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
        ((post ctx width).quantumLayout.zeroLabel, leftRef)
        ((post ctx width).quantumLayout.zeroLabel, rightRef)))
  exact scalar.trans (by rw [mul_assoc])

private lemma cells_reference (older : RuntimeCtx .quantum) (count : Nat)
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State older Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : Store (MeasurementCells.context older 2 count) → ℂ)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((MeasurementCells.allocate (model := CapacityQuery.model width) older 2 count).execute
        environment Reference state) (fun entry _ => weight entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight (MeasurementCells.pushStore 2 count entry.1)) leftRef rightRef := by
  induction count with
  | zero =>
      rw [MeasurementCells.allocate, Circuit.execute_id,
        ExecutionState.referenceFiberSum_mapClassical]
      rfl
  | succ count induction =>
      let middle := MeasurementCells.context older 2 count
      let first := MeasurementCells.allocate (model := CapacityQuery.model width) older 2 count
      let last := Circuit.retain (model := CapacityQuery.model width) middle
        middle.canonicalFreshKey (.finite 2) middle.canonicalFreshKey_fresh
      let pull := fun store : Store middle => weight
        (store.pushRetained middle.canonicalFreshKey (.finite 2) middle.canonicalFreshKey_fresh)
      refine (Circuit.referenceFiberSum_execute_seq first last environment state weight
        leftRef rightRef).trans ?_
      refine (Circuit.referenceFiberSum_execute_retain (gates := AlgorithmGate.model)
        (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
        (classicalOracles := .empty) middle.canonicalFreshKey (.finite 2)
        middle.canonicalFreshKey_fresh environment (first.execute environment Reference state)
        weight leftRef rightRef).trans ?_
      exact induction pull

private def afterAllocation (store : Store ctx) : Store (post ctx width) :=
  MeasurementCells.pushStore 2 (2 * width)
    (store.pushRetained ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh)

private lemma allocation_reference (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : Store (post ctx width) → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum ((allocate ctx width).execute environment Reference state)
      (fun entry _ => weight entry.1) leftRef rightRef =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight (afterAllocation ctx width entry.1)) leftRef rightRef := by
  let first := retainPhase ctx width
  let last := retainCells ctx width
  let retained := first.execute environment Reference state
  refine (Circuit.referenceFiberSum_execute_seq first last environment state weight
    leftRef rightRef).trans ?_
  refine (cells_reference width (packedContext ctx width) (2 * width) environment
    retained weight leftRef rightRef).trans ?_
  exact Circuit.referenceFiberSum_execute_retain (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := .empty) ctx.canonicalFreshKey (.bits (2 * width))
    ctx.canonicalFreshKey_fresh environment state
    (fun store => weight (MeasurementCells.pushStore 2 (2 * width) store)) leftRef rightRef

/-- All actual source, query and readout operations pull back a weight on the final Store. -/
lemma code_reference_pullback {N : Nat} (bounds : RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width)) (weight : Store (post ctx width) → ℂ)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    ∃ before : Store ctx → ℂ, ∀ leftRef rightRef : Reference.Index,
      ExecutionState.referenceFiberSum
        ((code ctx width wires modulus sample parameter).execute
          (CapacityQuery.environment bounds) Reference state)
        (fun entry _ => weight entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state (fun entry _ => before entry.1) leftRef rightRef := by
  let environment := CapacityQuery.environment bounds
  let draw := Sampler.Capacity.draw (model := CapacityQuery.model width) modulus sample parameter
  let allocation := allocate ctx width
  let parameterRef : CInputRef ctx (ParameterShape width) := .storage parameter.toCStorageRef
  let member := memberReadout ctx width wires parameterRef
  let drawn := draw.execute environment Reference state
  let allocated := allocation.execute environment Reference drawn
  let earlier := memberWeight ctx width wires bounds parameterRef weight
  let drawWeight := fun store => earlier (afterAllocation ctx width store)
  refine ⟨fun store => ∑ raw : Fin (2 ^ (residueProposalCount * width)),
    (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) *
      drawWeight (Sampler.Capacity.drawnStore (model := CapacityQuery.model width)
        modulus sample parameter store raw), ?_⟩
  intro leftRef rightRef
  have drawnSeed := Sampler.Capacity.draw_seeded (environment := environment)
    modulus sample parameter ctx.quantumLayout.zeroLabel state seeded
  have allocatedSeed := allocate_seeded ctx width environment drawn drawnSeed
  refine (Circuit.referenceFiberSum_execute_seq draw (allocation.seq member)
    environment state weight leftRef rightRef).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq allocation member
    environment drawn weight leftRef rightRef).trans ?_
  refine (memberReadout_reference_pullback ctx width wires bounds parameterRef weight
    allocated allocatedSeed leftRef rightRef).trans ?_
  refine (allocation_reference ctx width environment drawn earlier leftRef rightRef).trans ?_
  exact Sampler.Capacity.draw_reference modulus sample parameter (environment := environment)
    state (fun store _ => drawWeight store) leftRef rightRef

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
