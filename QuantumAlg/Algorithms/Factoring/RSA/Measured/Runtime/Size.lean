/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Stored syntax of the actual runtime RSA retry wrapper -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

private def memberGroupBound (memberSize : Nat) : Nat :=
  1 + membersPerBatch * (memberSize + 1)

private def batchComponentsBound (sourceSize setupSize memberSize recoverySize : Nat) : Nat :=
  sourceSize + setupSize + memberGroupBound memberSize + recoverySize

/-- The positive run stores the real prefix, every batch and the final selection. -/
def positiveCodeSizeLimit (laterCount frameSize sourceSize preparationSize setupSize memberSize
    recoverySize selectionSize : Nat) : Nat :=
  let batch := batchComponentsBound sourceSize setupSize memberSize recoverySize
  8 + frameSize + preparationSize + batch + selectionSize + laterCount * (4 + batch)

private lemma members_size_le (count : Nat) (batch : Fin count) (memberSize : Nat)
    (bounded : ∀ index, (member base noQuantum N modulus count batch index).size ≤ memberSize) :
    (members base noQuantum N modulus count batch).size ≤ memberGroupBound memberSize :=
  Circuit.forRange_size_le membersPerBatch memberSize _ bounded

private lemma firstMemberPrefix_size_le (laterCount frameSize sourceSize preparationSize
    setupSize : Nat)
    (frame : (allocate base N (laterCount + 1)).size ≤ frameSize)
    (draw : (firstSource base N modulus laterCount).size ≤ sourceSize)
    (preparation : (prepareBank base noQuantum N modulus (laterCount + 1)).size ≤ preparationSize)
    (setup : (setupBatch base noQuantum N modulus (laterCount + 1) 0).size ≤ setupSize) :
    (firstMemberPrefix base noQuantum N modulus laterCount).size ≤
      3 + frameSize + sourceSize + preparationSize + setupSize := by
  change 1 + (allocate base N (laterCount + 1)).size +
    (1 + (firstSource base N modulus laterCount).size +
      (1 + (prepareBank base noQuantum N modulus (laterCount + 1)).size +
        (setupBatch base noQuantum N modulus (laterCount + 1) 0).size)) ≤ _
  omega

private lemma nextBatch_size_le (count : Nat) (batch : Fin count)
    (sourceSize setupSize memberSize recoverySize : Nat)
    (draw : (nextSource base noQuantum N modulus count batch).size ≤ sourceSize)
    (setup : (setupBatch base noQuantum N modulus count batch).size ≤ setupSize)
    (worker : ∀ index, (member base noQuantum N modulus count batch index).size ≤ memberSize)
    (recovery : (recoverCode base noQuantum N modulus count batch).size ≤ recoverySize) :
    (nextBatchCode base noQuantum N modulus count batch).size ≤
      3 + batchComponentsBound sourceSize setupSize memberSize recoverySize := by
  have workers := members_size_le base noQuantum N modulus count batch memberSize worker
  change 1 + (nextSource base noQuantum N modulus count batch).size +
    (1 + (setupBatch base noQuantum N modulus count batch).size +
      (1 + (members base noQuantum N modulus count batch).size +
        (recoverCode base noQuantum N modulus count batch).size)) ≤ _
  unfold batchComponentsBound
  omega

private abbrev laterBatchesCode (laterCount : Nat) :
    Circuit Model (bankContext base noQuantum N (laterCount + 1))
      (bankContext base noQuantum N (laterCount + 1)) :=
  Circuit.forRange laterCount (fun index =>
    nextBatchCode base noQuantum N modulus (laterCount + 1) index.succ)

private lemma laterBatches_size_le (laterCount : Nat)
    (sourceSize setupSize memberSize recoverySize : Nat)
    (draw : ∀ index : Fin laterCount,
      (nextSource base noQuantum N modulus (laterCount + 1) index.succ).size ≤ sourceSize)
    (setup : ∀ batch, (setupBatch base noQuantum N modulus (laterCount + 1) batch).size ≤ setupSize)
    (worker : ∀ batch index,
      (member base noQuantum N modulus (laterCount + 1) batch index).size ≤ memberSize)
    (recovery : ∀ batch,
      (recoverCode base noQuantum N modulus (laterCount + 1) batch).size ≤ recoverySize) :
    (laterBatchesCode base noQuantum N modulus laterCount).size ≤
      1 + laterCount * (4 + batchComponentsBound sourceSize setupSize memberSize recoverySize) :=
  by
    let batch := batchComponentsBound sourceSize setupSize memberSize recoverySize
    let later := fun index : Fin laterCount =>
      nextBatchCode base noQuantum N modulus (laterCount + 1) index.succ
    have bounded (index : Fin laterCount) : (later index).size ≤ 3 + batch :=
      nextBatch_size_le base noQuantum N modulus (laterCount + 1) index.succ
        sourceSize setupSize memberSize recoverySize (draw index)
        (setup index.succ) (worker index.succ) (recovery index.succ)
    have size := Circuit.forRange_size_le laterCount (3 + batch) later bounded
    change (Circuit.forRange laterCount later).size ≤ 1 + laterCount * (4 + batch)
    exact size.trans_eq (by ring)

private lemma positiveCode_size (laterCount : Nat) :
    (positiveStoredCode base noQuantum N modulus laterCount).size =
      1 + (firstMemberPrefix base noQuantum N modulus laterCount).size +
        (1 + (1 + (members base noQuantum N modulus (laterCount + 1) 0).size +
          (recoverCode base noQuantum N modulus (laterCount + 1) 0).size) +
          (1 + (laterBatchesCode base noQuantum N modulus laterCount).size +
            (select base noQuantum N (laterCount + 1)).size)) := by
  simp only [positiveStoredCode, laterBatchesCode, Circuit.circuit_seq_size]

/-- Keep the independent allowances attached to each literal child of the actual run. -/
private structure PositiveSizeAllowance
    (laterCount frameSize sourceSize preparationSize setupSize memberSize recoverySize
      selectionSize : Nat) : Prop where
  frame : (allocate base N (laterCount + 1)).size ≤ frameSize
  firstDraw : (firstSource base N modulus laterCount).size ≤ sourceSize
  draw : ∀ index : Fin laterCount,
    (nextSource base noQuantum N modulus (laterCount + 1) index.succ).size ≤ sourceSize
  preparation : (prepareBank base noQuantum N modulus (laterCount + 1)).size ≤ preparationSize
  setup : ∀ batch, (setupBatch base noQuantum N modulus (laterCount + 1) batch).size ≤ setupSize
  worker : ∀ batch index,
    (member base noQuantum N modulus (laterCount + 1) batch index).size ≤ memberSize
  recovery : ∀ batch,
    (recoverCode base noQuantum N modulus (laterCount + 1) batch).size ≤ recoverySize
  selection : (select base noQuantum N (laterCount + 1)).size ≤ selectionSize

/-- Compose independent numerical component allowances along the same actual positive code. -/
lemma positiveStoredCode_size_le (laterCount frameSize sourceSize preparationSize
    setupSize memberSize recoverySize selectionSize : Nat)
    (allowance : PositiveSizeAllowance base noQuantum N modulus laterCount frameSize
      sourceSize preparationSize setupSize memberSize recoverySize selectionSize) :
    (positiveStoredCode base noQuantum N modulus laterCount).size ≤
      positiveCodeSizeLimit laterCount frameSize sourceSize preparationSize setupSize memberSize
        recoverySize selectionSize := by
  let batch := batchComponentsBound sourceSize setupSize memberSize recoverySize
  have first := firstMemberPrefix_size_le base noQuantum N modulus laterCount frameSize sourceSize
    preparationSize setupSize allowance.frame allowance.firstDraw allowance.preparation
    (allowance.setup 0)
  have firstWorkers := members_size_le base noQuantum N modulus (laterCount + 1) 0
    memberSize (allowance.worker 0)
  have remaining := laterBatches_size_le base noQuantum N modulus laterCount sourceSize
    setupSize memberSize recoverySize allowance.draw allowance.setup
    allowance.worker allowance.recovery
  rw [positiveCode_size]
  calc
    _ ≤ 1 + (3 + frameSize + sourceSize + preparationSize + setupSize) +
          (1 + (1 + memberGroupBound memberSize + recoverySize) +
            (1 + (1 + laterCount * (4 + batch)) + selectionSize)) := by
      have firstRound := Nat.add_le_add (Nat.add_le_add_left firstWorkers 1) (allowance.recovery 0)
      have laterAndFinish := Nat.add_le_add (Nat.add_le_add_left remaining 1) allowance.selection
      exact Nat.add_le_add (Nat.add_le_add_left first 1)
        (Nat.add_le_add (Nat.add_le_add_left firstRound 1) laterAndFinish)
    _ = _ := by
      unfold positiveCodeSizeLimit
      dsimp only [batch, batchComponentsBound]
      ring

/-- The existing compatibility theorem refers to the same fully stored syntax. -/
lemma positiveCode_size_le (input : Input N) (laterCount frameSize sourceSize preparationSize
    setupSize memberSize recoverySize selectionSize : Nat)
    (allowance : PositiveSizeAllowance base noQuantum N modulus laterCount frameSize
      sourceSize preparationSize setupSize memberSize recoverySize selectionSize) :
    (positiveCode base noQuantum N modulus input laterCount).size ≤
      positiveCodeSizeLimit laterCount frameSize sourceSize preparationSize setupSize memberSize
        recoverySize selectionSize :=
  positiveStoredCode_size_le base noQuantum N modulus laterCount frameSize sourceSize
    preparationSize setupSize memberSize recoverySize selectionSize allowance

/-- The actual zero-batch run stores exactly the retained empty result instruction. -/
lemma run_zero_size (input : Input N) :
    (run base noQuantum N modulus input 0).code.size = 1 := rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
