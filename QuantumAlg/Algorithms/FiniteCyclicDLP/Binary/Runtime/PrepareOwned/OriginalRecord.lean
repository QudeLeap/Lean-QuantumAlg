/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Operator
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Pair.Frame
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Record
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # The real lexical preparation applies the original parallel word on its full record -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime UnitaryCircuit

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}

private def sourcePreparation {ctx : RuntimeCtx .quantum}
    (layout : geometry.layout.wires = ctx.quantumLayout.wires)
    {N : Nat} (positive : 0 < N) (within : N < 2 ^ (geometry.orderWidth + 1))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : geometry.oracleModel.Interpretation) : UnitaryOperator ctx.register :=
  (unitaryOfEqualWires geometry.layout ctx.quantumLayout layout
    (phaseWorkspaceWord geometry (paidSourceWord geometry positive within fits))).matrix
      environment

private def ScopedUnitaryRecord {outer ctx : RuntimeCtx .quantum}
    (environment : (geometry.model G).Environment)
    (order : CInputRef outer (.unsignedWord (geometry.orderWidth + 1))) (N : Nat)
    (operator : UnitaryOperator ctx.register) (transport : Transport outer ctx)
    (code : Circuit (geometry.model G) ctx ctx) : Prop :=
  ∃ record : Store ctx → Store ctx × code.Path,
    Circuit.HasStoreUnitaryRecordOn
      (fun store => (store.read (transport.liftInput order)).toNat = N)
      code record (fun _ => operator) environment ∧ RecordKeepsReads transport record

private lemma scopedUnitary_workspace {outer ctx : RuntimeCtx .quantum}
    (environment : (geometry.model G).Environment)
    (order : CInputRef outer (.unsignedWord (geometry.orderWidth + 1))) (N : Nat)
    (operator : UnitaryOperator ctx.register) (transport : Transport outer ctx)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (code : Circuit (geometry.model G) (ctx.addWorkspace key shape fresh)
      (ctx.addWorkspace key shape fresh))
    (inside : ScopedUnitaryRecord (ctx := ctx.addWorkspace key shape fresh) environment order N
      operator (transport.underWorkspace key shape fresh) code) :
    ScopedUnitaryRecord environment order N operator transport
      (Circuit.workspace (model := geometry.model G) ctx key shape fresh code) := by
  obtain ⟨record, actual, preserves⟩ := inside
  let outer := Circuit.workspaceStoreRecord (model := geometry.model G) key shape fresh code record
  refine ⟨outer, ?_, ?_⟩
  · exact Circuit.HasStoreUnitaryRecordOn.workspace key shape fresh code record (fun _ => operator)
      environment (fun store => (store.read (transport.liftInput order)).toNat = N)
      (fun store =>
        (store.read ((transport.underWorkspace key shape fresh).liftInput order)).toNat = N)
      actual (by
        intro store admitted
        rw [Transport.liftInput_underWorkspace, Store.read_pushWorkspace_underWorkspace]
        exact admitted)
  · intro store observedShape observed
    let pushed := store.pushWorkspace key shape fresh
    let selected := (record pushed).1
    change (Store.popWorkspace key shape fresh selected).read
        (transport.liftInput (.storage observed)) = _
    rw [Store.read_popWorkspace_underWorkspace, ← Transport.liftInput_underWorkspace]
    exact (preserves pushed observed).trans (by
      rw [Transport.liftInput_underWorkspace, Store.read_pushWorkspace_underWorkspace])

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    {caller : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (owned : caller.entries = before ++ .ownedLayout key geometry.layout :: after)
    (order : CInputRef caller (.unsignedWord (geometry.orderWidth + 1)))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (layout : geometry.layout.wires = caller.quantumLayout.wires)
    (environment : (geometry.model G).Environment)

private lemma prepareOwned_body_original_record {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    {inner : RuntimeCtx .quantum} (cells : Cells inner (prepareOwnedShapes geometry))
    (distinct : cells.Distinct) (lift : Transport caller inner)
    (separated : cells.TransportSeparated lift) (same : caller.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix caller inner) :
    ScopedUnitaryRecord environment order N
      (sourcePreparation (layout.trans (quantumLayout_wires_of_quantumWires same))
        positive within fits environment.quantum) lift
      (prepareOwnedBody geometry G before after key owned order fits cells distinct lift
        separated same extension) := by
  let front := ownedWorkspacePrefix extension ++ before
  let entry := openedEntry geometry before after key owned extension
  let sourceWord := paidSourceWord geometry positive within fits
  let physical := layout.trans (quantumLayout_wires_of_quantumWires same)
  let expected := expectedPairOperator geometry before after key owned fits extension positive
    within environment.quantum
  have sameOperator : expected = sourcePreparation physical positive within fits
      environment.quantum := by
    have transported := viewPhaseOperator_restores geometry front after key entry
      (sourceWord.matrix environment.quantum)
    have unchanged := originalPhaseOperator_eq_native geometry front after key entry
      physical environment.quantum sourceWord
    exact transported.trans unchanged
  obtain ⟨record, written⟩ :=
    prepareOwnedBody_original geometry G before after key owned order fits cells distinct lift
      separated same extension positive within environment
  refine ⟨record, written.1.congr_operator ?_, written.2⟩
  intro store supported
  exact sameOperator

/-- Actual allocation and release preserve the original native preparation on supported orders. -/
lemma prepareOwned_executes_original {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1)) :
    ScopedUnitaryRecord environment order N
      (sourcePreparation layout positive within fits environment.quantum) (Transport.id caller)
      (prepareOwned geometry G before after key owned order fits) := by
  let property {inner : RuntimeCtx .quantum} (lift : Transport caller inner)
      (same : caller.quantumWires = inner.quantumWires) (code : Circuit (geometry.model G)
        inner inner) :=
    ScopedUnitaryRecord environment order N
      (sourcePreparation (layout.trans (quantumLayout_wires_of_quantumWires same))
        positive within fits environment.quantum) lift code
  exact withCellsWithQuantumWiresFrom_property (model := geometry.model G)
    (Transport.id caller) rfl (prepareOwnedShapes geometry)
    (fun {inner} cells distinct lift separated same extension =>
      prepareOwnedBody geometry G before after key owned order fits (inner := inner)
        cells distinct lift separated same extension)
    property
    (fun {_} lift same key shape fresh code inside =>
      scopedUnitary_workspace environment order N
        (sourcePreparation (layout.trans (quantumLayout_wires_of_quantumWires same))
          positive within fits environment.quantum) lift key shape fresh code inside)
    (fun {_} cells distinct lift separated same extension =>
      prepareOwned_body_original_record geometry G before after key owned order fits layout
        environment positive within cells distinct lift separated same extension)

/-- Closing both owned work packages restores every original caller read in the same record. -/
lemma prepareOwned_original_store_record {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1)) :
    let code := prepareOwned geometry G before after key owned order fits
    ∃ path : Store caller → code.Path,
      Circuit.HasStoreUnitaryRecordOn (fun store => (store.read order).toNat = N)
        code (fun store => (store, path store))
        (fun _ => sourcePreparation layout positive within fits environment.quantum) environment
      := by
  obtain ⟨record, actual, keeps⟩ := prepareOwned_executes_original geometry G before after key
    owned order fits layout environment positive within
  have stable : ∀ store, (record store).1 = store := by
    intro store
    apply Store.store_eq_of_storage_reads
    intro shape ref
    have observed := keeps store ref
    simpa only [Transport.liftInput_id] using observed
  have recast : record = fun store => (store, (record store).2) := by
    funext store
    exact Prod.ext (stable store) rfl
  refine ⟨fun store => (record store).2, ?_⟩
  rw [← recast]
  simpa only [Transport.liftInput_id] using actual

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
