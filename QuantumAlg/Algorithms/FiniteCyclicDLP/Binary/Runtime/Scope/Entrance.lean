/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Seed
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operands
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program.Order
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Density
import all QuantumAlg.Core.Execution.Basis.Seeded.Local

/-! # Actual lexical entry and the order guard retain the original prepared zero bank -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma pure_of_normal_seed {ctx : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) (seed : ctx.register.Index)
    (normal : state.IsNormalized) (started : BasisSeeded.Holds seed state) :
    (StatePromise.pure (NormalizedVector.ket seed)).Holds
      state.quantumMarginal.marginalLeft := by
  have exactState := BasisSeeded.basisSeeded_localDensity state seed started normal
  have mass : (DensityOperator.ofPure (NormalizedVector.ket seed)).mass = 1 := by
    rw [← exactState, DensityOperator.marginalLeft_mass, ExecutionState.quantumMarginal_mass]
    exact normal
  rw [exactState]
  change (DensityOperator.ofPure (NormalizedVector.ket seed)).matrix =
    (DensityOperator.ofPure (NormalizedVector.ket seed)).mass • _
  rw [mass, one_smul]

private lemma terminalState_seeded
    {ctx : RuntimeCtx .quantum} {Reference : Register} {H : Type} [Fintype H]
    (shapes : List CShape) (state : State ctx Reference H)
    (normal : state.IsNormalized) (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    let actual := terminalFrameFrom (Transport.id ctx) rfl shapes
    let started := terminalStateFrom (Transport.id ctx) rfl Reference shapes state
    started.IsNormalized ∧ BasisSeeded.Holds actual.1.quantumLayout.zeroLabel started := by
  let holds {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
      (state : State inner Reference H) :=
    state.IsNormalized ∧ BasisSeeded.Holds inner.quantumLayout.zeroLabel state
  apply terminalState_allowed (Transport.id ctx) rfl Reference holds
  · intro inner move key shape fresh state prior
    refine ⟨(state.pushWorkspace_mass key shape fresh).trans prior.1, ?_⟩
    let after := state.pushWorkspace key shape fresh
    have equal : after.quantumMarginal = state.quantumMarginal :=
      ExecutionState.mapClassical_quantumMarginal state _
    apply Reusable.seeded_of_pure after
    rw [equal]
    exact pure_of_normal_seed state inner.quantumLayout.zeroLabel prior.1 prior.2
  · exact ⟨normal, seeded⟩

private lemma readout_no_borrowed (geometry : Geometry) (G : Type*) [Group G] [Fintype G]
    (count : Nat) : (readoutContext geometry G count).borrowedQuantumWires = [] := by
  have measurement_no_borrowed (amount : Nat) :
      (MeasurementCells.context (bankContext geometry G) 2 amount).borrowedQuantumWires = [] := by
    induction amount with
    | zero => rfl
    | succ amount ih =>
      simp only [MeasurementCells.context, RuntimeCtx.borrowedQuantumWires_addRetained, ih]
  unfold readoutContext
  rw [RuntimeCtx.borrowedQuantumWires_addRetained]
  exact measurement_no_borrowed (measurements geometry count)

private lemma canonicalScope_no_borrowed (geometry : Geometry) (G : Type*) [Group G] [Fintype G]
    {inner : RuntimeCtx .quantum}
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    inner.borrowedQuantumWires = [] := by
  have retained : (resultContext geometry G).borrowedQuantumWires = [] := by
    let parent := measured geometry G
    change (parent.addRetained parent.canonicalFreshKey
      (.option (.unsignedWord geometry.phaseWidth))
      parent.canonicalFreshKey_fresh).borrowedQuantumWires = []
    rw [RuntimeCtx.borrowedQuantumWires_addRetained]
    exact readout_no_borrowed geometry G (capacity geometry)
  unfold RuntimeCtx.borrowedQuantumWires at retained ⊢
  rw [extension.entries, List.flatMap_append, retained, List.append_nil]
  have added (entries : List (StorageKey × CShape)) :
      (entries.map (fun entry => RuntimeEntry.storage (kind := .quantum) entry.1
        .workspace entry.2)).flatMap RuntimeEntry.borrowedQuantumWires = [] := by
    induction entries with
    | nil => rfl
    | cons head tail ih =>
      simpa only [List.map_cons, List.flatMap_cons, RuntimeEntry.borrowedQuantumWires,
        List.nil_append] using ih
  exact added extension.cells

universe u

private lemma allocateResult_seeded (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (environment : (geometry.model G).Environment) (Reference : Register)
    {H : Type} [Fintype H]
    (state : State (measured geometry G) Reference ((geometry.model G).HiddenState × H))
    (ready : BasisSeeded.Holds (measured geometry G).quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (resultContext geometry G).quantumLayout.zeroLabel
      ((allocateResult geometry G).execute environment Reference state) := by
  let before := measured geometry G
  let shape := CShape.option (.unsignedWord geometry.phaseWidth)
  let skip := Circuit.id (model := geometry.model G) (allowAllocation := true) before
  let add := Circuit.retain (model := geometry.model G) before before.canonicalFreshKey
    shape before.canonicalFreshKey_fresh
  change BasisSeeded.Holds (ctx := before.addRetained before.canonicalFreshKey shape
    before.canonicalFreshKey_fresh) before.quantumLayout.zeroLabel
    ((skip.seq add).execute environment Reference state)
  have retainedReady : BasisSeeded.Holds before.quantumLayout.zeroLabel
      (skip.execute environment Reference state) := by
    unfold skip
    rw [Circuit.execute_id]
    let tag := fun entry : (geometry.model G).HiddenState × H => (entry.1, (entry.2, ()))
    have carried := BasisSeeded.mapHistory before.quantumLayout.zeroLabel state ready tag
    have mapped : state.mapHistory tag = state.mapClassical (fun row =>
        (row.1, (row.2.1, (row.2.2, ())))) := by
      unfold State.mapHistory
      exact ExecutionState.executionState_mapClassical_congr _ rfl
    exact mapped ▸ carried
  exact BasisSeeded.seq skip add environment _ state
    (BasisSeeded.retain environment before.quantumLayout.zeroLabel _ retainedReady
      before.canonicalFreshKey shape before.canonicalFreshKey_fresh)

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (inputs : Inputs geometry G ctx)

local notation "m" => geometry.model G

/-- The actual stored order comparison preserves the full pure bank in every reference fiber. -/
lemma orderGuard_seeded
    (one : CWriteRef ctx (.unsignedWord (geometry.orderWidth + 1)))
    (flag : CWriteRef ctx .bit) (environment : (m).Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State ctx Reference ((m).HiddenState × H))
    (normal : state.IsNormalized) (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    BasisSeeded.Holds ctx.quantumLayout.zeroLabel
      ((orderGuard inputs one flag).execute environment Reference state) := by
  let final := (orderGuard inputs one flag).execute environment Reference state
  have equal : final.quantumMarginal = state.quantumMarginal := by
    unfold final
    rw [orderGuard_executes, ExecutionState.mapClassical_quantumMarginal]
  apply Reusable.seeded_of_pure final
  rw [equal]
  exact pure_of_normal_seed state ctx.quantumLayout.zeroLabel normal seeded

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
