/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Terminal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Service.Operator
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Ports
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair.Frame
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Frame
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local.Operands

/-! # The actual two-bank callback uses the old source matrix on each supported order word -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller inner : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (cells : Cells inner (prepareOwnedShapes geometry)) (distinct : cells.Distinct)
    (lift : Transport caller inner) (separated : cells.TransportSeparated lift)
    (same : caller.quantumWires = inner.quantumWires) (extension : WorkspacePrefix caller inner)

private def expectedPairOperator {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (meaning : geometry.oracleModel.Interpretation) : UnitaryOperator inner.register :=
  let front := ownedWorkspacePrefix extension ++ before
  let entry := openedEntry geometry before after key owned extension
  let opened := scopeOfPhases geometry front after key entry
  opened.view.liftUnitary (phaseSourceOperator geometry
    (viewPhasePorts geometry front after key entry)
    (fun port => (congrArg QuantumWire.dimension
      (viewPhasePorts_wire geometry front after key entry port)).trans (geometryQubit geometry _))
    positive within fits meaning)

/-- The actual callback acts by the original pair of words, including each full stored path. -/
lemma prepareOwnedBody_original {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (environment : (geometry.model G).Environment) :
    let code := prepareOwnedBody geometry G before after key owned order fits cells distinct lift
      separated same extension
    ∃ record : Store inner → Store inner × code.Path,
      Circuit.HasStoreUnitaryRecordOn (fun store => (store.read (lift.liftInput order)).toNat = N)
        code record (fun _ => expectedPairOperator geometry before after key owned fits
          extension positive within environment.quantum) environment ∧ RecordKeepsReads lift
            record := by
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
  let code := pairCode (oracles := geometry.oracleModel) opened.view placement borrowed services
  let record := pairRecord (oracles := geometry.oracleModel) opened.view placement borrowed services
  let operator := pairOperator (oracles := geometry.oracleModel) opened.view placement borrowed
    environment.quantum
  let expected := expectedPairOperator geometry before after key owned fits extension
    positive within environment.quantum
  have executed : Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read (lift.liftInput order)).toNat = N) code record operator
      environment := by
    intro Reference History finite state supported
    exact preparePair_executeRecord opened.view placement borrowed services environment
      Reference state
  have equality : ∀ store, (store.read (lift.liftInput order)).toNat = N →
      operator store = expected := by
    intro store supported
    have reading : ((opened.view.store store).read borrowed).toNat = N := by
      change (((opened.view.store store).read
        ((lift.compose (viewTransport opened.view)).liftInput order))).toNat = _
      rw [Transport.liftInput_compose, viewTransport_reads _ _ _, supported]
    have fresh : ∀ item ∈ work.leftCells.keys, item ∉ borrowed.storageKeys :=
      fun _ present => Cells.workspaceCells_transportSeparated_avoids_of_mem work.leftCells
        (lift.compose (viewTransport opened.view)) work.leftSeparated present order
    have native := phasePair_operator_eq opened work.leftCells work.rightCells work.leftDistinct
      work.rightDistinct fits firstQubits secondQubits work.apart positive within
      (viewPhasePorts geometry front after key entry)
      (fun port => (congrArg QuantumWire.dimension
        (viewPhasePorts_wire geometry front after key entry port)).trans (geometryQubit geometry _))
      (viewPhasePorts_left_wire geometry front after key entry)
      (viewPhasePorts_right_wire geometry front after key entry) borrowed
      (opened.view.store store) reading fresh work.cross environment.quantum
    let child := twoBankPreparation (oracles := geometry.oracleModel) placement borrowed
    let left := phaseFirstBank opened work.leftCells work.leftDistinct fits firstQubits
    let right := phaseSecondBank opened work.rightCells work.rightDistinct fits secondQubits
    let record := twoBankPreparationRecord (oracles := geometry.oracleModel) placement borrowed
      left.record right.record
    let matrix := twoBankPreparationOperator (oracles := geometry.oracleModel)
      placement borrowed left.record
      (left.operator environment.quantum) (right.operator environment.quantum)
    have clean := keepServiceOperator_eq_child child record matrix (opened.view.store store)
    exact congrArg (OwnedLayoutView.liftUnitary opened.view) (clean.trans native)
  refine ⟨record, executed.congr_operator equality, ?_⟩
  intro store shape ref
  let moved := lift.compose (viewTransport opened.view)
  let old := lift.liftStorage ref
  let seen := opened.view.storage old
  have leftAside : seen.key ∉ work.leftCells.keys := by
    intro included
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem work.leftCells moved
      work.leftSeparated included (.storage ref) (List.mem_singleton_self _)
  have rightAside : seen.key ∉ work.rightCells.keys := by
    intro included
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem work.rightCells moved
      work.rightSeparated included (.storage ref) (List.mem_singleton_self _)
  obtain ⟨inFrame, sameRead⟩ := phasePair_frame_storage opened work.leftCells work.rightCells
    work.leftDistinct work.rightDistinct fits firstQubits secondQubits work.apart seen
    leftAside rightAside
  have leftKey : placement.leftOrder.key ∈ work.leftCells.keys :=
    bankInLocalContext_order_key opened.first work.leftCells work.leftDistinct
      (phaseFirstFits opened fits) firstQubits
  have rightKey : placement.rightOrder.key ∈ work.rightCells.keys :=
    bankInLocalContext_order_key opened.second work.rightCells work.rightDistinct
      (phaseSecondFits opened fits) secondQubits
  exact preparePair_frame_read (oracles := geometry.oracleModel) opened.view placement borrowed
    services old inFrame sameRead (fun equal => leftAside (equal ▸ leftKey))
    (fun equal => rightAside (equal ▸ rightKey)) store


end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
