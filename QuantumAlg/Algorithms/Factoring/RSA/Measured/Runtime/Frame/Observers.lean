/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Separation
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Setup
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Original RSA observations through the four paid operand writes

The additional generator, exponent, encoding and target cells are used by
the executed arithmetic. Original batch observations are invariant under
those four writes, as proved from their actual allocated storage keys.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (N count : Nat)

/-- The original Store observations agree outside the four shared setup destinations. -/
def OriginalReadsAgree (left right : Store (callerContext base N count)) : Prop :=
  ∀ {shape : CShape} (ref : CStorageRef (callerContext base N count) shape),
    (∀ which, Trial.operandKey (frameCells base N count) which ≠ ref.key) →
      left.read (.storage ref) = right.read (.storage ref)

/-- An original observer is determined by the unchanged original Store reads. -/
def OriginalObserver (weight : Store (callerContext base N count) → ℂ) : Prop :=
  ∀ left right, OriginalReadsAgree base N count left right → weight left = weight right

private lemma frame_operand_key (which : Trial.OperandCell) :
    Trial.operandKey (frameCells base N count) which =
      Trial.operandKey (operands base N) which := by
  cases which <;> simp only [Trial.operandKey, frameCells,
    Recycling.ClassicalFrame.rsaRecyclingFrame_liftWrite_key]

private lemma original_fresh_read {shape : CShape}
    (slot : CWriteRef (callerContext base N count) shape) (fresh : slot.key ∉
      (operandContext base N).keys) (which : Trial.OperandCell) :
    Trial.operandKey (frameCells base N count) which ≠ slot.key := by
  rw [frame_operand_key]
  intro same
  apply fresh
  rw [← same, ← RetainedCells.references_keys_append_base,
    ← operand_keys_readback, operand_key_at]
  exact List.mem_append_left _ (List.get_mem _ _)

/-- Values in the original allocated batch frame are equal under the read agreement. -/
lemma originalReadsAgree_fresh {shape : CShape}
    {left right : Store (callerContext base N count)}
    (same : OriginalReadsAgree base N count left right)
    (slot : CWriteRef (callerContext base N count) shape)
    (fresh : slot.key ∉ (operandContext base N).keys) :
    left.read (FirstAccepted.cellRead slot) = right.read (FirstAccepted.cellRead slot) :=
  same slot.toCStorageRef (original_fresh_read base N count slot fresh)

/-- Writing the same literal result preserves agreement of all original reads. -/
lemma originalReadsAgree_write {shape : CShape}
    {left right : Store (callerContext base N count)}
    (same : OriginalReadsAgree base N count left right)
    (destination : CWriteRef (callerContext base N count) shape) (value : shape.Value) :
    OriginalReadsAgree base N count (left.write destination value)
      (right.write destination value) := by
  intro otherShape ref free
  by_cases equal : destination.key = ref.key
  · have shapes := CStorageRef.storageRef_shape_eq_of_key destination.toCStorageRef ref equal
    cases shapes
    have refs := CStorageRef.storageRef_eq_of_key destination.toCStorageRef ref equal
    cases refs
    rw [Store.read_write_same, Store.read_write_same]
  · rw [Store.read_write_other _ _ _ _ equal, Store.read_write_other _ _ _ _ equal]
    exact same ref free

variable (noQuantum : base.quantumWires = [])
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (batch : Fin count)

/-- The actual bank-local setup preserves all original observations on the parent Store. -/
lemma setup_original_reads
    (before : Store (bankContext base noQuantum N count)) :
    let next := Trial.setupStep (liveModulus base noQuantum N count modulus)
      (liveParameter base noQuantum N count batch) (bankCells base noQuantum N count) before
    OriginalReadsAgree base N count (setupCallerView base noQuantum N count next.1)
      (setupCallerView base noQuantum N count before) := by
  intro next shape ref free
  have preserved (which : Trial.OperandCell) :
      Trial.operandKey (bankCells base noQuantum N count) which ∉
        (bankInput noQuantum N count (.storage ref)).storageKeys := by
    simp only [bankInput, ClassicalWorkspace.Transport.liftInput_storageKeys,
      CInputRef.storageKeys, List.mem_singleton, bank_operand_key]
    exact fun equal => free which ((frame_operand_key base N count which).trans equal)
  rw [parent_input_read, parent_input_read]
  exact Trial.setup_read_other (liveModulus base noQuantum N count modulus)
    (liveParameter base noQuantum N count batch) (bankCells base noQuantum N count) before
    (bankInput noQuantum N count (.storage ref)) preserved

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
