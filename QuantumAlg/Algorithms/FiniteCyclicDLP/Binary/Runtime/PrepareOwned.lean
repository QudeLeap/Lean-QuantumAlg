/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Partition
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Transport
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Package

/-! # The existing hold-and-release workspace runs both paid preparations on the real bank -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
  {caller : RuntimeCtx .quantum}

private def viewTransport {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) : Transport original viewed where
  liftStorage := view.storage
  liftStorage_key := fun _ => rfl
  liftStorage_role := fun _ => rfl

private abbrev prepareOwnedShapes :=
  bankWorkShapes geometry.orderWidth ++ bankWorkShapes geometry.orderWidth

private def ownedWorkspacePrefix {inner : RuntimeCtx .quantum}
    (extension : WorkspacePrefix caller inner) : List (RuntimeEntry .quantum) :=
  extension.cells.map (fun cell => RuntimeEntry.storage cell.1 .workspace cell.2)

private lemma openedEntry (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    {inner : RuntimeCtx .quantum} (extension : WorkspacePrefix caller inner) :
    inner.entries = (ownedWorkspacePrefix extension ++ before) ++
      .ownedLayout key geometry.layout :: after :=
  extension.preservesEntry before after (.ownedLayout key geometry.layout) owned

private structure OpenedWorkspace {inner : RuntimeCtx .quantum}
    (opened : ExponentView geometry inner) (lift : Transport caller inner) where
  leftCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth)
  rightCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth)
  leftDistinct : leftCells.Distinct
  rightDistinct : rightCells.Distinct
  leftSeparated : leftCells.TransportSeparated (lift.compose (viewTransport opened.view))
  rightSeparated : rightCells.TransportSeparated (lift.compose (viewTransport opened.view))
  cross : List.Disjoint leftCells.keys rightCells.keys
  apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
    (bankLocalContext opened.second rightCells rightDistinct).keys

private def allocateOpenedWorkspace (before after : List (RuntimeEntry .quantum))
    (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (prepareOwnedShapes geometry))
    (distinct : cells.Distinct) (lift : Transport caller inner)
    (separated : cells.TransportSeparated lift) (extension : WorkspacePrefix caller inner) :
    OpenedWorkspace geometry
      (scopeOfPhases geometry (ownedWorkspacePrefix extension ++ before) after key
        (openedEntry geometry before after key owned extension)) lift := by
  let opened := scopeOfPhases geometry (ownedWorkspacePrefix extension ++ before) after key
    (openedEntry geometry before after key owned extension)
  let move := viewTransport opened.view
  let all := transportCells move cells
  let shapes := bankWorkShapes geometry.orderWidth
  let parts := Cells.Partition.split shapes all
  have allDistinct := workspaceCells_transportCells_distinct move cells distinct
  have keys : (parts.1.keys ++ parts.2.keys).Nodup := by
    rw [Cells.Partition.split_keys shapes all]
    exact Cells.workspaceCells_distinct_keys_nodup all allDistinct
  have cross := List.disjoint_of_nodup_append keys
  have separatedAll := workspaceCells_transportCells_transportSeparated lift move cells separated
  have childSeparated := Cells.Partition.split_transport_separated shapes all
    (lift.compose move) separatedAll
  have leftDistinct := (Cells.Partition.split_distinct shapes all allDistinct).1
  have rightDistinct := (Cells.Partition.split_distinct shapes all allDistinct).2
  have bankKeys : opened.first.key ≠ opened.second.key := by
    intro equal
    apply RuntimeCtx.runtimeCtx_canonicalFreshKey_fresh inner
    change key = inner.canonicalFreshKey at equal
    apply List.mem_map.mpr
    refine ⟨.ownedLayout key geometry.layout, ?_, equal⟩
    rw [extension.entries, owned]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_self ..))
  exact ⟨parts.1, parts.2, leftDistinct, rightDistinct, childSeparated.1, childSeparated.2,
    cross, bankLocalKeys_disjoint opened.first opened.second parts.1 parts.2
      leftDistinct rightDistinct bankKeys cross⟩

private def prepareOwnedBody (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum}
    (cells : Cells inner (prepareOwnedShapes geometry)) (distinct : cells.Distinct)
    (lift : Transport caller inner) (separated : cells.TransportSeparated lift)
    (_ : caller.quantumWires = inner.quantumWires) (extension : WorkspacePrefix caller inner) :
    Circuit (geometry.model G) inner inner :=
  let front := ownedWorkspacePrefix extension ++ before
  let entry := openedEntry geometry before after key owned extension
  let opened := scopeOfPhases geometry front after key entry
  let work := allocateOpenedWorkspace geometry before after key owned cells distinct lift
    separated extension
  let placement := placePhaseBanks opened work.leftCells work.rightCells work.leftDistinct
    work.rightDistinct fits (leftQubits geometry front after key entry)
    (rightQubits geometry front after key entry) work.apart
  pairCode (oracles := geometry.oracleModel) opened.view placement
    ((lift.compose (viewTransport opened.view)).liftInput order)
    (ClassicalFiniteGroupOracle.model G)

/-- Allocate both fixed work packages, split the existing physical bank,
run the two paid preparations in parallel, then return to the original layout. -/
def prepareOwned (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) : Circuit (geometry.model G) caller
      caller :=
  withCellsWithQuantumWires (model := geometry.model G) caller (prepareOwnedShapes geometry)
    (fun {inner} cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits (inner := inner)
        cells distinct lift separated same extension)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
