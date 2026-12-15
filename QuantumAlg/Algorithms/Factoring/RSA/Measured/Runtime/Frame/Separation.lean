/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Trial.Operands
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Frame
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import Mathlib.Data.List.Nodup

/-! # Physical key separation for the actual common operands and measured destinations -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU

private lemma result_input_keys (m ell width : Nat) {shape : CShape} (count : Nat) :
    ∀ {ctx : RuntimeCtx .quantum} (input : CInputRef ctx shape),
      (RuntimeResults.liftInput m ell width input count).storageKeys = input.storageKeys := by
  induction count with
  | zero => intros; rfl
  | succ count induction =>
      intro ctx input
      unfold RuntimeResults.liftInput
      exact (induction _).trans (CInputRef.storageKeys_underRetained _ _ _ _)

variable [configuration : Configuration]

private lemma batches_input_keys (N : Nat) {shape : CShape} (count : Nat) :
    ∀ {ctx : RuntimeCtx .quantum} (input : CInputRef ctx shape),
      (Recycling.ClassicalFrame.batchesInput N input count).storageKeys = input.storageKeys := by
  induction count with
  | zero => intros; rfl
  | succ count induction =>
      intro ctx input
      unfold Recycling.ClassicalFrame.batchesInput
      refine (induction (Recycling.ClassicalFrame.batchInput N input)).trans ?_
      let sampled := ShorStyle.Canonical.Sampler.Retained.liftInput (N := N) input
      let final := RuntimeResults.liftInput (shortLogBits N) (tradeoffBits N)
        (arithmeticBits N) sampled membersPerBatch
      let frame := Recycling.ClassicalFrame.outcomes ctx N
      have sampledKeys : sampled.storageKeys = input.storageKeys := by
        unfold sampled ShorStyle.Canonical.Sampler.Retained.liftInput
        exact (CInputRef.storageKeys_underRetained _ _ _ _).trans
          (CInputRef.storageKeys_underRetained _ _ _ _)
      have finalKeys := (result_input_keys (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
        membersPerBatch sampled).trans sampledKeys
      exact (CInputRef.storageKeys_underRetained final frame.canonicalFreshKey
        (LatticeBatchRecoveryOutput.OutputShape N) frame.canonicalFreshKey_fresh).trans finalKeys

variable (base : RuntimeCtx .quantum) (N count : Nat)

/-- The borrowed modulus retains exactly its original physical keys. -/
lemma frame_modulus_keys (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) :
    (frameModulus N count modulus).storageKeys = modulus.storageKeys := by
  let borrowed := (RetainedCells.transport base (operandShapes N)).liftInput modulus
  let extended := Recycling.ClassicalFrame.batchesInput N borrowed count
  let last := Recycling.ClassicalFrame.batches N (operandContext base N) count
  exact (CInputRef.storageKeys_underRetained extended last.canonicalFreshKey
    (LatticeBatchRecoveryOutput.OutputShape N) last.canonicalFreshKey_fresh).trans
    ((batches_input_keys N count borrowed).trans
      (ClassicalWorkspace.Transport.liftInput_storageKeys _ modulus))

private lemma frame_modulus_key_mem_operands
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) {key : StorageKey}
    (present : key ∈ (frameModulus N count modulus).storageKeys) :
    key ∈ (operandContext base N).keys := by
  rw [frame_modulus_keys] at present
  exact CInputRef.storageKeys_subset_context
    ((RetainedCells.transport base (operandShapes N)).liftInput modulus)
    (by simpa only [ClassicalWorkspace.Transport.liftInput_storageKeys] using present)

/-- The source draw and its parameter write both avoid the borrowed modulus leaves. -/
lemma frame_source_writable (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (batch : Fin count) :
    (sampleRef base N count batch).key ∉ (frameModulus N count modulus).storageKeys ∧
      (parameterRef base N count batch).key ∉ (frameModulus N count modulus).storageKeys := by
  exact ⟨fun present => Recycling.ClassicalFrame.sample_fresh N (operandContext base N)
      count batch (frame_modulus_key_mem_operands base N count modulus present),
    fun present => Recycling.ClassicalFrame.parameter_fresh N (operandContext base N)
      count batch (frame_modulus_key_mem_operands base N count modulus present)⟩

/-- The same physical source separation holds after placing the measured bank. -/
lemma bank_source_writable (noQuantum : base.quantumWires = [])
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (batch : Fin count) :
    let live := bankInput noQuantum N count (frameModulus N count modulus)
    (bankWrite noQuantum N count (sampleRef base N count batch)).key ∉ live.storageKeys ∧
      (bankWrite noQuantum N count (parameterRef base N count batch)).key ∉ live.storageKeys := by
  simpa only [bankWrite, bankInput, ClassicalWorkspace.Transport.liftWrite_key,
    ClassicalWorkspace.Transport.liftInput_storageKeys] using
    frame_source_writable base N count modulus batch

private def operandIndex : Trial.OperandCell → Fin 4
  | .generator => 0
  | .exponent => 1
  | .encoding => 2
  | .target => 3

omit [Configuration] in
private lemma operand_index_injective : Function.Injective operandIndex := by
  intro first second same
  cases first <;> cases second <;> simp [operandIndex] at same ⊢

private abbrev operandKeys :=
  let cells := operands base N
  [cells.generator.key, cells.exponent.key, cells.encodedGenerator.key, cells.target.key]

omit [Configuration] in
private lemma operand_keys_readback :
    operandKeys base N = (RetainedCells.references base (operandShapes N)).keys := rfl

omit [Configuration] in
private lemma operand_key_at (which : Trial.OperandCell) :
    Trial.operandKey (operands base N) which = (operandKeys base N).get (operandIndex which) := by
  cases which <;> rfl

private lemma bank_operand_key (noQuantum : base.quantumWires = [])
    (which : Trial.OperandCell) :
    Trial.operandKey (bankCells base noQuantum N count) which =
      Trial.operandKey (operands base N) which := by
  cases which <;> simp only [Trial.operandKey, bankCells, bankWrite, frameCells,
    ClassicalWorkspace.Transport.liftWrite_key,
    Recycling.ClassicalFrame.rsaRecyclingFrame_liftWrite_key]

/-- The real paid setup writes distinct cells and leaves every borrowed modulus leaf alone. -/
lemma bank_setup_separation (noQuantum : base.quantumWires = [])
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) :
    Function.Injective (Trial.operandKey (bankCells base noQuantum N count)) ∧
      ∀ which, Trial.operandKey (bankCells base noQuantum N count) which ∉
        (bankInput noQuantum N count (frameModulus N count modulus)).storageKeys := by
  have nodup : (operandKeys base N).Nodup :=
    (operand_keys_readback base N).symm ▸ RetainedCells.references_keys_nodup base (operandShapes N)
  constructor
  · intro first second same
    simp only [bank_operand_key, operand_key_at] at same
    exact operand_index_injective (nodup.injective_get same)
  · intro which
    simp only [bank_operand_key, bankInput, ClassicalWorkspace.Transport.liftInput_storageKeys,
      frame_modulus_keys, operand_key_at]
    intro present
    have own : (operandKeys base N).get (operandIndex which) ∈
        (RetainedCells.references base (operandShapes N)).keys := by
      rw [← operand_keys_readback]
      exact List.get_mem _ _
    exact List.disjoint_left.mp (RetainedCells.references_keys_disjoint_base base
      (operandShapes N)) own (CInputRef.storageKeys_subset_context modulus present)

private lemma bank_new_write_avoids_setup (noQuantum : base.quantumWires = []) {shape : CShape}
    (result : CWriteRef (callerContext base N count) shape)
    (fresh : result.key ∉ (operandContext base N).keys) :
    ∀ which,
      Trial.operandKey (bankCells base noQuantum N count) which ∉
        (Trial.readCell (bankWrite noQuantum N count result)).storageKeys :=
  by
    intro which present
    have same : Trial.operandKey (operands base N) which = result.key := by
      simpa only [bank_operand_key, Trial.readCell, CInputRef.storageKeys,
        List.mem_singleton, bankWrite, ClassicalWorkspace.Transport.liftWrite_key] using present
    apply fresh
    rw [← same, ← RetainedCells.references_keys_append_base,
      ← operand_keys_readback, operand_key_at]
    exact List.mem_append_left _ (List.get_mem _ _)

/-- Paid setup cannot overwrite the parameter read by recovery. -/
lemma bank_parameter_avoids_setup (noQuantum : base.quantumWires = []) (batch : Fin count) :
    ∀ which, Trial.operandKey (bankCells base noQuantum N count) which ∉
      (Trial.readCell (bankWrite noQuantum N count
        (parameterRef base N count batch))).storageKeys :=
  bank_new_write_avoids_setup base N count noQuantum (parameterRef base N count batch)
    (Recycling.ClassicalFrame.parameter_fresh N (operandContext base N) count batch)

/-- Paid setup cannot overwrite the sample that produced the actual parameter. -/
lemma bank_sample_avoids_setup (noQuantum : base.quantumWires = []) (batch : Fin count) :
    ∀ which, Trial.operandKey (bankCells base noQuantum N count) which ∉
      (Trial.readCell (bankWrite noQuantum N count (sampleRef base N count batch))).storageKeys :=
  bank_new_write_avoids_setup base N count noQuantum (sampleRef base N count batch)
    (Recycling.ClassicalFrame.sample_fresh N (operandContext base N) count batch)

/-- A paid terminal write preserves the complete source parameter and all live arithmetic inputs. -/
lemma member_write_reads (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (batch : Fin count) (index : Fin membersPerBatch) (store : Store (callerContext base N count))
    (outcome : CShape.Value (.bits (measurementBits N))) :
    let cells := frameCells base N count
    let destination := packedRef base N count batch index
    let after := store.write destination outcome
    after.read (frameModulus N count modulus) = store.read (frameModulus N count modulus) ∧
      after.read (Trial.readCell cells.generator) = store.read (Trial.readCell cells.generator) ∧
      after.read (Trial.readCell cells.target) = store.read (Trial.readCell cells.target) ∧
      after.read (Trial.readCell (parameterRef base N count batch)) =
        store.read (Trial.readCell (parameterRef base N count batch)) := by
  dsimp only
  let destination := packedRef base N count batch index
  have fresh : destination.key ∉ (operandContext base N).keys :=
    Recycling.ClassicalFrame.rsaRecyclingFrame_packedRef_fresh (operandContext base N) N count
      batch index
  have operandRead {shape : CShape} (cell : CWriteRef (operandContext base N) shape) :
      (store.write destination outcome).read
          (Trial.readCell (Recycling.ClassicalFrame.liftWrite N count cell)) =
        store.read (Trial.readCell (Recycling.ClassicalFrame.liftWrite N count cell)) := by
    apply Store.read_write_other
    intro same
    apply fresh
    rw [same, Recycling.ClassicalFrame.rsaRecyclingFrame_liftWrite_key]
    exact CInputRef.storageKeys_subset_context (Trial.readCell cell) (List.mem_singleton_self _)
  have modulusFree : destination.key ∉ (frameModulus N count modulus).storageKeys := by
    intro present
    exact fresh (frame_modulus_key_mem_operands base N count modulus present)
  refine ⟨Store.read_write_of_not_mem_storageKeys store destination outcome _ modulusFree,
    operandRead (operands base N).generator, operandRead (operands base N).target, ?_⟩
  exact Store.read_write_other store destination _ outcome
    (Recycling.ClassicalFrame.rsaRecyclingFrame_packed_parameter_separate
      (operandContext base N) N count batch batch index)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
