/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Classical.Workspace.Positive
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair.Bounds
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local.Operands
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Terminal

/-! # The actual supported preparation records use the original parallel native allowance -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}

private def PreparationResources {N : Nat} (positive : 0 < N) {ctx : RuntimeCtx .quantum}
    (code : Circuit (geometry.model G) ctx ctx) (path : code.Path) : Prop :=
  ResourcePool.count (.gate (model := geometry.model G) AlgorithmGate.Coordinate.singleQubit)
      (code.resourcePool path) =
        2 * OrderPreparation.singleQubitCount (OrderExpansion.canonical N positive) ∧
    ResourcePool.count (.gate (model := geometry.model G) AlgorithmGate.Coordinate.cnot)
      (code.resourcePool path) =
        2 * OrderPreparation.cnotCount (OrderExpansion.canonical N positive) ∧
    code.quantumTime path ≤ 10 * (geometry.orderWidth + 1) + 1

private def SupportedPreparationResources {outer inner : RuntimeCtx .quantum}
    (environment : (geometry.model G).Environment)
    (order : CInputRef outer (.unsignedWord (geometry.orderWidth + 1))) {N : Nat}
    (positive : 0 < N)
    (lift : Transport outer inner) (code : Circuit (geometry.model G) inner inner) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State inner Reference ((geometry.model G).HiddenState × History)),
    (∀ entry, 0 < (state.block entry).mass → (entry.1.read (lift.liftInput order)).toNat = N) →
    ∀ entry, 0 < ((code.execute environment Reference state).block entry).mass →
      PreparationResources positive code entry.2.2.2

private lemma supportedPreparation_workspace {outer ctx : RuntimeCtx .quantum}
    (environment : (geometry.model G).Environment)
    (order : CInputRef outer (.unsignedWord (geometry.orderWidth + 1))) {N : Nat}
    (positive : 0 < N)
    (lift : Transport outer ctx) (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (body : Circuit (geometry.model G) (ctx.addWorkspace key shape fresh)
      (ctx.addWorkspace key shape fresh))
    (inside : SupportedPreparationResources environment order positive
      (lift.underWorkspace key shape fresh) body) :
    SupportedPreparationResources environment order positive lift
      (Circuit.workspace (model := geometry.model G) ctx key shape fresh body) := by
  intro Reference History finite state fixed returned supported
  let pushed := state.pushWorkspace key shape fresh
  let run := body.execute environment Reference pushed
  rw [Circuit.execute_workspace] at supported
  let pop (row : Store (ctx.addWorkspace key shape fresh) ×
      ((geometry.model G).HiddenState × (History × body.Path))) :=
    (Store.popWorkspace key shape fresh row.1, row.2)
  have equation : State.popWorkspace key shape fresh run =
      run.mapClassical pop := by
    unfold State.popWorkspace
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  change 0 < ((State.popWorkspace key shape fresh run).block returned).mass at supported
  rw [equation] at supported
  obtain ⟨entry, output, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff run pop returned).mp supported
  have fixedInside : ∀ entry, 0 < (pushed.block entry).mass →
      (entry.1.read ((lift.underWorkspace key shape fresh).liftInput order)).toNat = N := by
    intro entry live
    rw [Transport.liftInput_underWorkspace]
    exact State.pushWorkspace_positive_read state key shape fresh (lift.liftInput order)
      (fun word => word.toNat = N) fixed entry live
  have actual := inside Reference pushed fixedInside entry supported
  have same : entry.2.2.2 = returned.2.2.2 :=
    congrArg (fun record => record.2.2.2) output
  exact same ▸ actual

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller inner : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (cells : Cells inner (prepareOwnedShapes geometry)) (distinct : cells.Distinct)
    (lift : Transport caller inner) (separated : cells.TransportSeparated lift)
    (same : caller.quantumWires = inner.quantumWires) (extension : WorkspacePrefix caller inner)

private lemma prepareOwned_body_resources {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (environment : (geometry.model G).Environment) :
    SupportedPreparationResources environment order positive lift
      (prepareOwnedBody geometry G before after key owned order fits cells distinct lift
        separated same extension) := by
  let front := ownedWorkspacePrefix extension ++ before
  let entry := openedEntry geometry before after key owned extension
  let opened := scopeOfPhases geometry front after key entry
  let work := allocateOpenedWorkspace geometry before after key owned cells distinct lift
    separated extension
  let firstQubits := leftQubits geometry front after key entry
  let secondQubits := rightQubits geometry front after key entry
  let placement := placePhaseBanks opened work.leftCells work.rightCells work.leftDistinct
    work.rightDistinct fits firstQubits secondQubits work.apart
  let borrowed := (lift.compose (viewTransport opened.view)).liftInput order
  let services := ClassicalFiniteGroupOracle.model G
  let program := pairCode (oracles := geometry.oracleModel) opened.view placement borrowed services
  intro Reference History finite state initial outcome outcomeLive
  change 0 < ((program.execute environment Reference state).block outcome).mass at outcomeLive
  obtain ⟨source, readPath, sourceLive⟩ :=
    preparePair_supported_path opened.view placement borrowed services environment Reference
      state outcome outcomeLive
  change PreparationResources positive program outcome.2.2.2
  rw [← readPath]
  have known : ((opened.view.store source.1).read borrowed).toNat = N := by
    change (((opened.view.store source.1).read
      ((lift.compose (viewTransport opened.view)).liftInput order))).toNat = _
    rw [Transport.liftInput_compose, viewTransport_reads _ _ _, initial source sourceLive]
  have leftKey : placement.leftOrder.key ∈ work.leftCells.keys :=
    bankInLocalContext_order_key opened.first work.leftCells work.leftDistinct
      (phaseFirstFits opened fits) firstQubits
  have rightKey : placement.rightOrder.key ∈ work.rightCells.keys :=
    bankInLocalContext_order_key opened.second work.rightCells work.rightDistinct
      (phaseSecondFits opened fits) secondQubits
  have leftFresh : placement.leftOrder.key ∉ borrowed.storageKeys :=
    Cells.workspaceCells_transportSeparated_avoids_of_mem work.leftCells
      (lift.compose (viewTransport opened.view)) work.leftSeparated leftKey order
  have rightFresh : placement.rightOrder.key ∉ (readWord placement.leftOrder).storageKeys := by
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    intro sameKey
    exact List.disjoint_left.mp work.cross leftKey (sameKey ▸ rightKey)
  exact preparePair_record_resources opened.view placement borrowed services positive within
    (bankInLocalContext_inputLayout opened.first work.leftCells work.leftDistinct
      (phaseFirstFits opened fits) firstQubits)
    (bankInLocalContext_inputLayout opened.second work.rightCells work.rightDistinct
      (phaseSecondFits opened fits) secondQubits)
    (bankInLocalContext_prefixLayout opened.first work.leftCells work.leftDistinct
      (phaseFirstFits opened fits) firstQubits)
    (bankInLocalContext_prefixLayout opened.second work.rightCells work.rightDistinct
      (phaseSecondFits opened fits) secondQubits)
    source.1 known leftFresh rightFresh

/-- Exact counts and time bounds survive every real allocation on the same path. -/
lemma prepareOwned_supported_resources {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (environment : (geometry.model G).Environment) :
    SupportedPreparationResources environment order positive (Transport.id caller)
      (prepareOwned geometry G before after key owned order fits) :=
  withCellsWithQuantumWiresFrom_property (model := geometry.model G) (Transport.id caller) rfl
    (prepareOwnedShapes geometry)
    (fun {_} cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits cells distinct lift separated
        same extension)
    (fun {_} lift _ code => SupportedPreparationResources environment order positive lift code)
    (fun _ _ key shape fresh body bound =>
      supportedPreparation_workspace environment order positive _ key shape fresh body bound)
    (fun cells distinct lift separated same extension =>
      prepareOwned_body_resources geometry G before after key owned order fits cells distinct
        lift separated same extension positive within environment)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
