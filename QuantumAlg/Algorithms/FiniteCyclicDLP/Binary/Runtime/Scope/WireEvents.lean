/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Program.ControlResources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Counts
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # Classical scopes and retained recovery add no physical charge to the selected rounds -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines

noncomputable section

private lemma selectedCount_le_slots {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth : Nat} (reads : RetryReads ctx countWidth)
    (slots : Nat) (labels : Fin slots → Nat) (round : Fin slots → Circuit model ctx ctx)
    (path : (selectedSampling reads slots labels round).Path) :
    selectedCount reads slots labels round path ≤ slots := by
  induction slots with
  | zero => exact Nat.le_refl 0
  | succ slots ih =>
    let tail := selectedCount reads slots (fun index => labels index.succ)
      (fun index => round index.succ) path.2
    change branchCount path.1.2 + tail ≤ slots + 1
    have one {A : Type} (branch : A ⊕ Unit) : branchCount branch ≤ 1 := by
      cases branch <;> simp [branchCount]
    have head := one path.1.2
    exact (Nat.add_le_add head (ih _ _ path.2)).trans_eq (Nat.add_comm 1 slots)

private lemma selectedSampling_count_le_capacity {model : ExecutionModel}
    [BitWord.Selected model] {ctx : RuntimeCtx model.kind} {countWidth : Nat}
    (reads : RetryReads ctx countWidth) (slots : Nat) (labels : Fin slots → Nat)
    (rounds : Fin slots → Circuit model ctx ctx) (event : Resource.Event model)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (bound : Nat) (bounded : ∀ slot path,
      ResourcePool.count event ((rounds slot).resourcePool path) ≤ bound)
    (path : (selectedSampling reads slots labels rounds).Path) :
    ResourcePool.count event ((selectedSampling reads slots labels rounds).resourcePool path) ≤
      slots * bound := by
  have selected : selectedCount reads slots labels rounds path ≤ slots :=
    selectedCount_le_slots reads slots labels rounds path
  exact (selectedSampling_nonclassical_count_le reads slots labels rounds event outside bound
    bounded path).trans (Nat.mul_le_mul_right bound selected)

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => Geometry.model geometry G

private def scopedRound {ctx : RuntimeCtx .quantum} (scope : ScopedRounds geometry G ctx)
    (slot : Fin (capacity geometry)) : Circuit m ctx ctx :=
  roundWithPreparation scope.preparation scope.same scope.qubits
    (List.ofFn (scope.readouts slot)) scope.reset

private def scopedSampling {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) : Circuit m ctx ctx :=
  selectedSampling (model := m) scope.reads (capacity geometry) Fin.val
    (scopedRound geometry G scope)

private lemma scopedSampling_physical_event_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (event : Resource.Event m) (bound : Nat)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (bounded : ∀ slot path,
      ResourcePool.count event ((scopedRound geometry G scope slot).resourcePool path) ≤ bound)
    (path : (scopedSampling geometry G scope).Path) :
    ResourcePool.count event ((scopedSampling geometry G scope).resourcePool path) ≤
      capacity geometry * bound :=
  @selectedSampling_count_le_capacity m _ ctx _ scope.reads (capacity geometry) Fin.val
    (scopedRound geometry G scope) event outside bound bounded path

private lemma quiet_seq_event_le {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (first second : Circuit model ctx ctx)
    (event : Resource.Event model) (bound : Nat) (path : (first.seq second).Path)
    (silent : ResourcePool.count event (first.resourcePool path.1) = 0)
    (paid : ResourcePool.count event (second.resourcePool path.2) ≤ bound) :
    ResourcePool.count event ((first.seq second).resourcePool path) ≤ bound := by
  rw [Circuit.resourcePool_count_seq, silent, Nat.zero_add]
  exact paid

private lemma quiet_around_event_le {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (first middle last : Circuit model ctx ctx)
    (event : Resource.Event model) (bound : Nat) (path : (first.seq (middle.seq last)).Path)
    (opening : ResourcePool.count event (first.resourcePool path.1) = 0)
    (closing : ResourcePool.count event (last.resourcePool path.2.2) = 0)
    (paid : ResourcePool.count event (middle.resourcePool path.2.1) ≤ bound) :
    ResourcePool.count event ((first.seq (middle.seq last)).resourcePool path) ≤ bound := by
  apply quiet_seq_event_le first (middle.seq last) event bound path opening
  rw [Circuit.resourcePool_count_seq, closing, Nat.add_zero]
  exact paid

private lemma fixed_choice_event_le {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (condition : CInputRef ctx .bit)
    (zero many : Circuit model ctx ctx) (event : Resource.Event model) (bound : Nat)
    (validZero : ∀ path, ResourcePool.count event (zero.resourcePool path) ≤ bound)
    (validMany : ∀ path, ResourcePool.count event (many.resourcePool path) ≤ bound)
    (path : (Circuit.ifBit condition zero many).Path) :
    ResourcePool.count event ((Circuit.ifBit condition zero many).resourcePool path) ≤ bound := by
  cases path with
  | inl trivial => exact validZero trivial
  | inr work => exact validMany work

private lemma scopedBody_when_many_physical_event_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (event : Resource.Event m) (bound : Nat)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (notService : ∀ coordinate, .classicalQuery coordinate ≠ event)
    (bounded : ∀ slot path,
      ResourcePool.count event ((scopedRound geometry G scope slot).resourcePool path) ≤ bound)
    (path : (ScopedRounds.body geometry G scope).Path) :
    ResourcePool.count event ((ScopedRounds.body geometry G scope).resourcePool path) ≤
      capacity geometry * bound := by
  let calibration := RetryController.into (model := m) scope.inputs.order scope.retry
  let sampling := scopedSampling geometry G scope
  let recovery := recover scope.inputs scope.reads (capacity geometry) scope.samples scope.output
  let work : Circuit m ctx ctx := calibration.seq (sampling.seq recovery)
  change ResourcePool.count event (work.resourcePool path) ≤ _
  let select : sampling.Path := path.2.1
  have quietCalibration : ResourcePool.count event (calibration.resourcePool path.1) = 0 :=
    calibration_count_zero scope.inputs scope.retry event outside path.1
  have quietRecovery : ResourcePool.count event (recovery.resourcePool path.2.2) = 0 :=
    recover_nonclassical_count_zero scope.inputs scope.reads (capacity geometry) scope.samples
      scope.output event outside notService path.2.2
  have paid : ResourcePool.count event (sampling.resourcePool select) ≤ capacity geometry * bound :=
    scopedSampling_physical_event_le geometry G scope event bound outside bounded select
  exact quiet_around_event_le calibration sampling recovery event (capacity geometry * bound)
    path quietCalibration quietRecovery paid

private lemma scopedRounds_physical_event_le {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (event : Resource.Event m) (bound : Nat)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (notService : ∀ coordinate, .classicalQuery coordinate ≠ event)
    (bounded : ∀ slot path,
      ResourcePool.count event ((scopedRound geometry G scope slot).resourcePool path) ≤ bound)
    (path : (ScopedRounds.program geometry G scope).Path) :
    ResourcePool.count event ((ScopedRounds.program geometry G scope).resourcePool path) ≤
      capacity geometry * bound := by
  let guard := orderGuard scope.inputs scope.one scope.trivial
  let zero := FiniteCyclicDLP.Trivial.Native.zeroInto (model := m) scope.output
  let body := ScopedRounds.body geometry G scope
  let flag : CInputRef ctx .bit := .storage scope.trivial.toCStorageRef
  let limit := capacity geometry * bound
  have noRounds (empty : zero.Path) : ResourcePool.count event (zero.resourcePool empty) ≤ limit :=
    (trivial_count_zero scope.output event outside empty).le.trans (Nat.zero_le _)
  have taken := scopedBody_when_many_physical_event_le geometry G scope event bound
    outside notService bounded
  have branch := fixed_choice_event_le flag zero body event limit noRounds taken
  have quiet := orderGuard_count_zero scope.inputs scope.one scope.trivial event outside path.1
  exact quiet_seq_event_le guard (Circuit.ifBit flag zero body) event limit path quiet
    (branch path.2)

/-- The lexical scope preserves the bound of each actually selected physical round. -/
private lemma scopedBody_physical_event_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (event : Resource.Event m) (bound : Nat)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (notService : ∀ coordinate, .classicalQuery coordinate ≠ event)
    (bounded : ∀ {inner : RuntimeCtx .quantum}
      (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
      (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
      (same : (resultContext geometry G).quantumWires = inner.quantumWires)
      (extension : WorkspacePrefix (resultContext geometry G) inner),
      let scope := scopedRoundsAt geometry G fits cells distinct lift same extension
      ∀ slot path, ResourcePool.count event ((scopedRound geometry G scope slot).resourcePool path)
        ≤ bound)
    (path : (scopedBody geometry G fits).Path) :
    ResourcePool.count event ((scopedBody geometry G fits).resourcePool path) ≤
      capacity geometry * bound := by
  unfold scopedBody withCellsWithQuantumWires
  refine withCellsWithQuantumWiresFrom_property (model := m)
    (Transport.id (resultContext geometry G)) rfl (controlShapes geometry ++ retryShapes geometry)
    (fun cells distinct lift _ same extension =>
      scopedBodyAt geometry G fits cells distinct lift same extension)
    (fun _ _ circuit => ∀ row, ResourcePool.count event (circuit.resourcePool row) ≤
      capacity geometry * bound)
    (fun _ _ _ _ _ _ bodyBound selected => bodyBound selected) ?_ path
  intro inner cells distinct lift separated same extension selected
  let scope := scopedRoundsAt geometry G fits cells distinct lift same extension
  exact scopedRounds_physical_event_le geometry G scope event bound outside notService
    (bounded cells distinct lift same extension) selected

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
