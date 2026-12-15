/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Run
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts.Retained
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts.Selected
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Full
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.PathResources

/-! # Actual recovery service calls pay the original budget at the same paid count -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines
open OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth capacity : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "t" => OrderPreparation.width source

private def groupServiceCallsPerAttempt (width : Nat) :
    ClassicalFiniteGroupOracle.Coordinate → Nat
  | .reset => 1
  | .groupOperation => 2 * width
  | .equalityTest => 1

private lemma recoverSample_group_service_le {geometry : Geometry}
    (coordinate : ClassicalFiniteGroupOracle.Coordinate) (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry))
    (selection : FirstAccepted.Refs ctx geometry.phaseWidth)
    (path : (recoverSample inputs sample selection).Path) :
    ResourcePool.count (.classicalQuery (model := geometry.model G) coordinate)
      ((recoverSample inputs sample selection).resourcePool path) ≤
        groupServiceCallsPerAttempt geometry.phaseWidth coordinate := by
  let event : Resource.Event (geometry.model G) := .classicalQuery coordinate
  have outside : ∀ label, .classicalOperation label ≠ event := by
    intro label
    simp [event]
  have bound := recoverSample_count_le inputs sample selection event outside path
  cases coordinate <;>
    simpa [groupServiceCallsPerAttempt, event, ResourcePool.count_add, ResourcePool.count_nsmul,
      ResourcePool.count_singleton, Nat.mul_comm] using bound

/-- The actual selected attempts individually pay the existing service coordinates. -/
lemma recover_supported_group_service_le (nontrivial : source.order ≠ 1)
    (coordinate : ClassicalFiniteGroupOracle.Coordinate)
    (inputs : Inputs geom G ctx) (reads : RetryReads ctx countWidth)
    (samples : Fin capacity → CInputRef ctx (sampleShape geom))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (count : Nat) (within : count ≤ capacity) (fits : capacity ≤ 2 ^ countWidth)
    (quantum : (geom).oracleModel.Interpretation)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference ((Geometry.model geom G).HiddenState × H))
    (paid : fixedCount (model := Geometry.model geom G) reads state count) :
    let code := recover inputs reads capacity samples output
    PositivePath code (recoveryEnvironmentAt quantum) state (fun path =>
      ResourcePool.count (.classicalQuery (model := Geometry.model geom G) coordinate)
        (code.resourcePool path) ≤ count * groupServiceCallsPerAttempt t coordinate) := by
  let runtimeModel := Geometry.model geom G
  let event : Resource.Event runtimeModel := .classicalQuery coordinate
  let perAttempt := groupServiceCallsPerAttempt (geom).phaseWidth coordinate
  let env := recoveryEnvironmentAt (G := G) quantum
  let spec := BinaryEndpoint.recoverySpec source nontrivial
  let body {inner : RuntimeCtx .quantum} (cells : Cells inner (selectorShapes t))
      (_ : cells.Distinct) (move : Transport ctx inner) (_ : cells.TransportSeparated move) :=
    let selection := selectorRefs cells
    (selectedSampling (liftRetryReads reads move) capacity Fin.val (fun slot =>
      recoverSample (liftInputs inputs move) (move.liftInput (samples slot)) selection)).seq
      (BitWord.instruction (execution := runtimeModel)
        (selectionPack selection (move.liftWrite output)))
  let Bound {inner : RuntimeCtx .quantum} (move : Transport ctx inner)
      (code : Circuit runtimeModel inner inner) :=
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (input : State inner Reference ((runtimeModel).HiddenState × History)),
      (∀ row, 0 < (input.block row).mass →
        (row.1.read (move.liftInput reads.count)).toNat = count) →
      PositivePath code env input (fun path =>
        ResourcePool.count event (code.resourcePool path) ≤ count * perAttempt)
  have bound := withCellsFrom_property (model := runtimeModel) (Transport.id ctx) (selectorShapes t)
    (fun cells distinct move separated => body cells distinct move separated) Bound
    (fun move key shape fresh body inside =>
      positive_count_workspace reads.count count event (count * perAttempt) env move key shape
        fresh body inside) (by
    intro inner cells distinct move separated Ref History finite input fixed
    let selection := selectorRefs cells
    let active := liftRetryReads reads move
    let original := liftInputs inputs move
    let sample := fun slot => move.liftInput (samples slot)
    let rounds := fun slot : Fin capacity => recoverSample original (sample slot) selection
    let op := selectionPack selection (move.liftWrite output)
    have distinctKeys : (selectorKeys selection).Nodup :=
      (selectorKeys_cells cells).symm ▸ cells.workspaceCells_distinct_keys_nodup distinct
    have apart : ∀ key ∈ selectorKeys selection, key ∉ active.count.storageKeys := by
      intro key present
      exact cells.workspaceCells_transportSeparated_avoids_of_mem move separated
        ((selectorKeys_cells cells) ▸ present) reads.count
    have retain (slot : Fin capacity) (Ref : Register) {History : Type} [Fintype History]
        (before : State inner Ref ((runtimeModel).HiddenState × History)) (value : Nat)
        (fixed : fixedCount (model := runtimeModel) active before value) :
        fixedCount (model := runtimeModel) active ((rounds slot).execute env Ref before) value := by
      exact recoverSample_retainsCount source original (sample slot) selection distinctKeys spec
        rfl quantum active apart Ref before value fixed
    have off : ∀ coordinate, .classicalOperation coordinate ≠ event := by
      intro label
      simp [event]
    have childBudget (slot : Fin capacity) (path : (rounds slot).Path) :
        ResourcePool.count event ((rounds slot).resourcePool path) ≤ perAttempt :=
      recoverSample_group_service_le (geometry := geom) coordinate original (sample slot)
        selection path
    exact selected_checks_service_le (model := runtimeModel) active rounds env fits within op
      event off perAttempt childBudget retain input fixed)
  apply bound Reference state
  intro row live
  rw [Transport.liftInput_id]
  exact paid row live

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
