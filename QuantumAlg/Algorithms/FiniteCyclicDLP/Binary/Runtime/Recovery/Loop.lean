/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Attempt
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Reference

/-! # The same stored count determines which checked samples update first-accepted -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines
open OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)
    {ctx : RuntimeCtx .quantum} {countWidth : Nat}

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
local notation "t" => OrderPreparation.width source

private def recoveryKeys (reads : RetryReads ctx countWidth)
    (selection : FirstAccepted.Refs ctx t) : List StorageKey :=
  reads.slot.key :: reads.active.key :: selectorKeys selection

private lemma selector_keeps_selectedOption (reads : RetryReads ctx countWidth)
    (selection : FirstAccepted.Refs ctx t) (slot : Nat) (store : Store ctx)
    (separate : ∀ key ∈ selectorKeys selection, key ≠ reads.slot.key ∧ key ≠ reads.active.key) :
    FirstAccepted.selectedOption selection
      (selectSlotRecord (model := m) reads slot store).1 =
      FirstAccepted.selectedOption selection store := by
  have accepted := separate selection.accepted.key (by simp [selectorKeys])
  have selected := separate selection.selected.key (by simp [selectorKeys])
  unfold FirstAccepted.selectedOption
  have flag := selectorRead (model := m) reads (FirstAccepted.cellRead selection.accepted) slot
    (by simpa only [FirstAccepted.cellRead, CInputRef.storageKeys, List.mem_singleton]
      using accepted.1.symm)
    (by simpa only [FirstAccepted.cellRead, CInputRef.storageKeys, List.mem_singleton]
      using accepted.2.symm) store
  have value := selectorRead (model := m) reads (FirstAccepted.cellRead selection.selected) slot
    (by simpa only [FirstAccepted.cellRead, CInputRef.storageKeys, List.mem_singleton]
      using selected.1.symm)
    (by simpa only [FirstAccepted.cellRead, CInputRef.storageKeys, List.mem_singleton]
      using selected.2.symm) store
  rw [flag, value]

/-- Both active and idle recovery arms preserve all disjoint caller reads, including the count. -/
lemma recoverSelectedSlot_original
    (inputs : Inputs geom G ctx) (sample : CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (selection : FirstAccepted.Refs ctx t) (reads : RetryReads ctx countWidth) (slot : Nat)
    (fits : slot < 2 ^ countWidth) (distinct : (selectorKeys selection).Nodup)
    (separate : ∀ key ∈ selectorKeys selection, key ≠ reads.slot.key ∧ key ≠ reads.active.key)
    (spec : ModulusSpec t) (modulus : spec.modulus = source.order)
    (outsideOrder : ∀ key ∈ recoveryKeys source reads selection, key ∉ inputs.order.storageKeys)
    (outsideGenerator : ∀ key ∈ recoveryKeys source reads selection,
      key ∉ inputs.generator.storageKeys)
    (outsideTarget : ∀ key ∈ recoveryKeys source reads selection, key ∉ inputs.target.storageKeys)
    (outsideSample : ∀ key ∈ recoveryKeys source reads selection, key ∉ sample.storageKeys)
    (quantum : (geom).oracleModel.Interpretation) :
    let child := recoverSample inputs sample selection
    let code := selectedSlot reads slot child
    ∃ record : Store ctx × (m).HiddenState → (Store ctx × (m).HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((m).HiddenState × History)),
        code.execute (recoveryEnvironmentAt (G := G) quantum) Reference state =
          state.mapClassical (fun row =>
            let result := record (row.1, row.2.1)
            (result.1.1, (result.1.2, (row.2.2, result.2))))) ∧
      ∀ before : Store ctx × (m).HiddenState,
        (∀ {shape : CShape} (read : CInputRef ctx shape),
          (∀ key ∈ recoveryKeys source reads selection, key ∉ read.storageKeys) →
          (record before).1.1.read read = before.1.read read) ∧
        (inputs.Matches before.1 source →
          FirstAccepted.selectedOption selection (record before).1.1 =
            FirstAccepted.retainFirst (FirstAccepted.selectedOption selection before.1)
              (if slot < (before.1.read reads.count).toNat then
                attemptOption source spec (before.1.read sample) else none)) := by
  let child := recoverSample inputs sample selection
  let environment := recoveryEnvironmentAt (G := G) quantum
  obtain ⟨recover, executes, correct⟩ :=
    recoverSample_original source inputs sample selection distinct spec modulus quantum
  refine ⟨selectedSlotRecord reads slot child recover,
    selectedSlot_executes_record reads slot child recover environment executes, ?_⟩
  intro before
  let checked := ((selectSlotRecord (model := m) reads slot before.1).1, before.2)
  have selected := selectedSlotRecord_store reads slot child recover fits before
  have kept {shape : CShape} (read : CInputRef ctx shape)
      (other : ∀ key ∈ recoveryKeys source reads selection, key ∉ read.storageKeys) :
      checked.1.read read = before.1.read read :=
    selectorRead (model := m) reads read slot
      (other reads.slot.key (by simp [recoveryKeys]))
      (other reads.active.key (by simp [recoveryKeys])) before.1
  have stable := selector_keeps_selectedOption source reads selection slot before.1 separate
  constructor
  · intro shape read other
    rw [selected]
    by_cases active : slot < (before.1.read reads.count).toNat
    · rw [ite_eq_left active]
      exact ((correct checked).1 read
        (fun key member => other key (by simp [recoveryKeys, member]))).trans
        (kept read other)
    · rw [ite_eq_right active]
      exact kept read other
  · intro admitted
    rw [selected]
    by_cases active : slot < (before.1.read reads.count).toNat
    · rw [ite_eq_left active, ite_eq_left active]
      have ready : inputs.Matches checked.1 source :=
        ⟨admitted.geometry_eq, (congrArg CShape.Value.toNat (kept inputs.order outsideOrder)).trans
          admitted.order_eq, (kept inputs.generator outsideGenerator).trans admitted.generator_eq,
          (kept inputs.target outsideTarget).trans admitted.target_eq⟩
      exact ((correct checked).2 ready).trans
        (congrArg₂ FirstAccepted.retainFirst stable
          (congrArg (attemptOption source spec) (kept sample outsideSample)))
    · rw [ite_eq_right active, ite_eq_right active]
      rw [stable]
      cases FirstAccepted.selectedOption selection before.1 <;> rfl

private def PaidAttemptRecord (inputs : Inputs geom G ctx)
    (sample : CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (selection : FirstAccepted.Refs ctx t) (reads : RetryReads ctx countWidth) (slot : Nat) :=
  Store ctx × (m).HiddenState → (Store ctx × (m).HiddenState) ×
    (selectedSlot (model := m) reads slot (recoverSample inputs sample selection)).Path

private def AttemptPreserves (inputs : Inputs geom G ctx)
    (sample : CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (selection : FirstAccepted.Refs ctx t) (reads : RetryReads ctx countWidth) (slot : Nat)
    (spec : ModulusSpec t)
    (record : PaidAttemptRecord source inputs sample selection reads slot) : Prop :=
  ∀ before : Store ctx × (m).HiddenState,
    (∀ {shape : CShape} (read : CInputRef ctx shape),
      (∀ key ∈ recoveryKeys source reads selection, key ∉ read.storageKeys) →
        (record before).1.1.read read = before.1.read read) ∧
    (inputs.Matches before.1 source →
      FirstAccepted.selectedOption selection (record before).1.1 =
        FirstAccepted.retainFirst (FirstAccepted.selectedOption selection before.1)
          (if slot < (before.1.read reads.count).toNat then
            attemptOption source spec (before.1.read sample) else none))

/-- The actual recovery loop folds the measurements selected by the paid count. -/
lemma recoverLoop_original (inputs : Inputs geom G ctx) (capacity : Nat)
    (samples : Fin capacity → CInputRef ctx (.fixedVector (t + t) (.finite 2)))
    (selection : FirstAccepted.Refs ctx t) (reads : RetryReads ctx countWidth)
    (slotLabel : Fin capacity → Nat) (spec : ModulusSpec t)
    (record : ∀ slot, PaidAttemptRecord source inputs (samples slot) selection reads
      (slotLabel slot))
    (correct : ∀ slot, AttemptPreserves source inputs (samples slot) selection reads
      (slotLabel slot) spec (record slot))
    (orderAside : ∀ key ∈ recoveryKeys source reads selection, key ∉ inputs.order.storageKeys)
    (generatorAside : ∀ key ∈ recoveryKeys source reads selection,
      key ∉ inputs.generator.storageKeys)
    (targetAside : ∀ key ∈ recoveryKeys source reads selection, key ∉ inputs.target.storageKeys)
    (countAside : ∀ key ∈ recoveryKeys source reads selection, key ∉ reads.count.storageKeys)
    (sampleAside : ∀ index key, key ∈ recoveryKeys source reads selection →
      key ∉ (samples index).storageKeys)
    (before : Store ctx × (m).HiddenState) (admitted : inputs.Matches before.1 source) :
    let code : Fin capacity → Circuit m ctx ctx := fun slot => selectedSlot (model := m)
      reads (slotLabel slot) (recoverSample inputs (samples slot) selection)
    let after := (Circuit.forRangeRecord (model := m) capacity code
      (fun slot entry => record slot entry) before).1.1
    FirstAccepted.selectedOption selection after =
      (List.ofFn (fun index =>
        if slotLabel index < (before.1.read reads.count).toNat then
          attemptOption source spec (before.1.read (samples index)) else none)).foldl
            FirstAccepted.retainFirst (FirstAccepted.selectedOption selection before.1) ∧
    ∀ {shape : CShape} (read : CInputRef ctx shape),
      (∀ key ∈ recoveryKeys source reads selection, key ∉ read.storageKeys) →
        after.read read = before.1.read read := by
  induction capacity generalizing before with
  | zero => exact ⟨rfl, by intros; rfl⟩
  | succ capacity ih =>
    let middle := (record 0 before).1
    have head := correct 0 before
    have still : inputs.Matches middle.1 source :=
      ⟨admitted.geometry_eq, (congrArg CShape.Value.toNat (head.1 inputs.order
        orderAside)).trans admitted.order_eq, (head.1 inputs.generator generatorAside).trans
          admitted.generator_eq, (head.1 inputs.target targetAside).trans admitted.target_eq⟩
    have remains := ih (fun index => samples index.succ) (fun index => slotLabel index.succ)
      (fun index => record index.succ) (fun index => correct index.succ)
      (fun index => sampleAside index.succ) middle still
    have countRead : middle.1.read reads.count = before.1.read reads.count :=
      head.1 reads.count countAside
    have sampleRead (index : Fin (capacity + 1)) :
        middle.1.read (samples index) = before.1.read (samples index) :=
      head.1 _ (sampleAside index)
    dsimp only [Circuit.forRangeRecord, Circuit.sequenceRecord]
    refine ⟨?_, ?_⟩
    · rw [remains.1, head.2 admitted, List.ofFn_succ, List.foldl_cons]
      simp only [countRead, sampleRead]
    · intro shape read outside
      exact (remains.2 read outside).trans (head.1 read outside)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
