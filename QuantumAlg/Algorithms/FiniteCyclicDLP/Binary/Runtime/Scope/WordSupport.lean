/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Alphabet
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.OperationSupport
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.WireEvents
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.WireEvents
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction

/-! # The actual order guard, controller, sampling and recovery use fixed word coordinates -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines RetryController

noncomputable section

private lemma count_zero_outside_pool {model : ExecutionModel} (event : Resource.Event model)
    {actual allowance : ResourcePool model} (bound : actual ≤ allowance)
    (absent : event ∉ allowance) : ResourcePool.count event actual = 0 := by
  have charged := ResourcePool.le_iff_count.mp bound event
  have empty : ResourcePool.count event allowance = 0 := Multiset.count_eq_zero.mpr absent
  exact Nat.eq_zero_of_le_zero (charged.trans_eq empty)

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

local notation "m" => Geometry.model geometry G
local notation "n" => geometry.orderWidth
local notation "t" => geometry.phaseWidth

private def guardAlphabet : ResourcePool m :=
  ConstantWord.envelope m (n + 1) + ResourcePool.singleton
    (.classicalOperation (BitWord.selectedCoordinate (execution := m) (.wordBinary .equal (n + 1))))

private def trivialAlphabet : ResourcePool m :=
  ResourcePool.ofList (FiniteCyclicDLP.Trivial.Native.zeroEvents m t)

private def calibrationAlphabet : ResourcePool m :=
  ResourcePool.ofList (RetryController.controllerAlphabet (model := m) n t)

private def selectionAlphabet : ResourcePool m := slotComparisonEnvelope m (countBits n)

private def preparationAlphabet : ResourcePool m :=
  ResourcePool.ofList ((preparationLabels n).map fun label =>
    .classicalOperation (BitWord.selectedCoordinate (execution := m) label))

private def recoveryAlphabet : ResourcePool m :=
  recoveryPool geometry G (countBits n) (capacity geometry)

/-- The alphabet depends only on the exposed widths and the granted word codec. -/
private def fullWordAllowanceAlphabet : ResourcePool m :=
  guardAlphabet geometry G + (trivialAlphabet geometry G + (calibrationAlphabet geometry G +
    (selectionAlphabet geometry G +
      (preparationAlphabet geometry G + recoveryAlphabet geometry G))))

private lemma orderGuard_pool_le {ctx : RuntimeCtx .quantum} (inputs : Inputs geometry G ctx)
    (one : CWriteRef ctx (.unsignedWord (n + 1))) (flag : CWriteRef ctx .bit)
    (path : (orderGuard inputs one flag).Path) :
    (orderGuard inputs one flag).resourcePool path ≤ guardAlphabet geometry G := by
  let load := ConstantWord.circuit (model := m) one 1
  let compare := BitWord.instruction (execution := m) (orderComparison inputs one flag)
  change load.resourcePool path.1 + compare.resourcePool path.2 ≤ _
  refine add_le_add (ConstantWord.constantWord_pool_le (model := m) one 1 path.1) ?_
  unfold compare Circuit.resourcePool
  rw [BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma sampling_word_not_in_allowance {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {countWidth slots : Nat}
    (reads : RetryReads ctx countWidth) (labels : Fin slots → Nat)
    (round : Fin slots → Circuit model ctx ctx) (event : Resource.Event model)
    (outsideSelector : event ∉ slotComparisonEnvelope model countWidth)
    (outsideRound : ∀ slot path,
      ResourcePool.count event ((round slot).resourcePool path) ≤ 0)
    (path : (selectedSampling reads slots labels round).Path) :
    ResourcePool.count event ((selectedSampling reads slots labels round).resourcePool path) ≤
      0 := by
  have selector (slot : Fin slots)
      (branch : (selectSlot (model := model) reads (labels slot)).Path) :
      ResourcePool.count event ((selectSlot (model := model) reads (labels slot)).resourcePool
        branch) = 0 :=
    count_zero_outside_pool event (selectSlot_pool_le (model := model) reads (labels slot) branch)
      outsideSelector
  simpa only [Nat.mul_zero] using
    selectedSampling_event_le reads slots labels round event 0 selector outsideRound path

private lemma scopedSampling_word_absent {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (coordinate : (m).ClassicalCoordinate)
    (outsideSelector : .classicalOperation coordinate ∉ selectionAlphabet geometry G)
    (prepare : ∀ path, ResourcePool.count (.classicalOperation coordinate)
      (scope.preparation.resourcePool path) = 0)
    (path : (scopedSampling geometry G scope).Path) :
    ResourcePool.count (.classicalOperation coordinate)
      ((scopedSampling geometry G scope).resourcePool path) ≤ 0 := by
  let rounds := scopedRound geometry G scope
  have silent (slot : Fin (capacity geometry)) (branch : (rounds slot).Path) :
      ResourcePool.count (.classicalOperation coordinate) ((rounds slot).resourcePool branch) ≤
        0 := by
    have same := round_classical_operation_count scope.preparation scope.same scope.qubits
      (List.ofFn (scope.readouts slot)) scope.reset coordinate branch
    exact (same.trans (prepare branch.1.1)).le
  exact @sampling_word_not_in_allowance m _ ctx _ (capacity geometry)
    scope.reads Fin.val rounds (.classicalOperation coordinate) outsideSelector silent path

private lemma scope_recovery_word_absent {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (event : Resource.Event m)
    (outside : event ∉ recoveryAlphabet geometry G)
    (path :
      (recover scope.inputs scope.reads (capacity geometry) scope.samples scope.output).Path) :
    ResourcePool.count event ((recover scope.inputs scope.reads (capacity geometry) scope.samples
      scope.output).resourcePool path) = 0 := by
  let total := capacity geometry
  let width := countBits geometry.orderWidth
  exact @recover_count_zero_of_absence G _ _ geometry ctx width scope.inputs scope.reads
    total scope.samples scope.output event outside path

private lemma chosenBody_word_absent {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (coordinate : (m).ClassicalCoordinate)
    (outsideCalibration : .classicalOperation coordinate ∉ calibrationAlphabet geometry G)
    (outsideSelector : .classicalOperation coordinate ∉ selectionAlphabet geometry G)
    (outsideRecovery : .classicalOperation coordinate ∉ recoveryAlphabet geometry G)
    (prepare : ∀ path, ResourcePool.count (.classicalOperation coordinate)
      (scope.preparation.resourcePool path) = 0)
    (path : (ScopedRounds.body geometry G scope).Path) :
    ResourcePool.count (.classicalOperation coordinate)
      ((ScopedRounds.body geometry G scope).resourcePool path) ≤ 0 := by
  let event : Resource.Event m := .classicalOperation coordinate
  let calibration := RetryController.into (model := m) scope.inputs.order scope.retry
  let sampling := scopedSampling geometry G scope
  let recovery := recover scope.inputs scope.reads (capacity geometry) scope.samples scope.output
  have quietCalibration : ResourcePool.count event (calibration.resourcePool path.1) = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro member
    have seen : event ∈ calibration.eventTrace path.1 := by
      simpa only [Circuit.resourcePool, ResourcePool.ofList, Multiset.mem_coe] using member
    have permitted := RetryController.controller_events_in_alphabet (model := m)
      scope.inputs.order scope.retry path.1 seen
    exact outsideCalibration (by
      simpa only [calibrationAlphabet, ResourcePool.ofList, Multiset.mem_coe] using permitted)
  have quietRecovery : ResourcePool.count event (recovery.resourcePool path.2.2) = 0 :=
    scope_recovery_word_absent geometry G scope event outsideRecovery path.2.2
  have paid := scopedSampling_word_absent geometry G scope coordinate outsideSelector
    prepare path.2.1
  exact quiet_around_event_le calibration sampling recovery event 0 path quietCalibration
    quietRecovery paid

private lemma scopedRounds_word_absent {ctx : RuntimeCtx .quantum}
    (scope : ScopedRounds geometry G ctx) (coordinate : (m).ClassicalCoordinate)
    (absent : .classicalOperation coordinate ∉ fullWordAllowanceAlphabet geometry G)
    (prepare : ∀ path, .classicalOperation coordinate ∉ preparationAlphabet geometry G →
      ResourcePool.count (.classicalOperation coordinate) (scope.preparation.resourcePool path) = 0)
    (path : (ScopedRounds.program geometry G scope).Path) :
    ResourcePool.count (.classicalOperation coordinate)
      ((ScopedRounds.program geometry G scope).resourcePool path) = 0 := by
  let event : Resource.Event m := .classicalOperation coordinate
  have missing : event ∉ guardAlphabet geometry G ∧ event ∉ trivialAlphabet geometry G ∧
      event ∉ calibrationAlphabet geometry G ∧ event ∉ selectionAlphabet geometry G ∧
      event ∉ preparationAlphabet geometry G ∧ event ∉ recoveryAlphabet geometry G := by
    simpa only [fullWordAllowanceAlphabet, Multiset.mem_add, not_or] using absent
  obtain ⟨noGuard, noTrivial, noCalibration, noSelector, noPrepare, noRecovery⟩ := missing
  let guard := orderGuard scope.inputs scope.one scope.trivial
  let zero := FiniteCyclicDLP.Trivial.Native.zeroInto (model := m) scope.output
  let body := ScopedRounds.body geometry G scope
  let flag : CInputRef ctx .bit := .storage scope.trivial.toCStorageRef
  have zeroQuiet (empty : zero.Path) : ResourcePool.count event (zero.resourcePool empty) ≤ 0 := by
    change ResourcePool.count event
      ((FiniteCyclicDLP.Trivial.Native.zeroInto (model := m) scope.output).resourcePool empty) ≤ 0
    rw [FiniteCyclicDLP.Trivial.Native.zeroInto_resourcePool]
    exact (Multiset.count_eq_zero.mpr noTrivial).le
  have chosen := chosenBody_word_absent geometry G scope coordinate noCalibration noSelector
    noRecovery (fun branch => prepare branch noPrepare)
  have guardQuiet : ResourcePool.count event (guard.resourcePool path.1) = 0 :=
    count_zero_outside_pool event
      (orderGuard_pool_le geometry G scope.inputs scope.one scope.trivial path.1) noGuard
  have choice := fixed_choice_event_le flag zero body event 0 zeroQuiet chosen path.2
  exact Nat.eq_zero_of_le_zero
    (quiet_seq_event_le guard (Circuit.ifBit flag zero body) event 0 path guardQuiet choice)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
