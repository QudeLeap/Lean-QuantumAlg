/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Allocation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
import all QuantumAlg.Core.Execution.Classical.Retained.Cells
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Stored syntax of the actual retained RSA runtime frame -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical ShortDLP.CompiledMAU

noncomputable section

private lemma retainedCells_size {model : ExecutionModel} (base : RuntimeCtx model.kind)
    (shapes : List CShape) :
    (RetainedCells.allocate (model := model) base shapes).size = 2 * shapes.length + 1 := by
  induction shapes with
  | nil => rfl
  | cons shape rest ih =>
      change 1 + (RetainedCells.allocate (model := model) base rest).size + 1 =
        2 * (rest.length + 1) + 1
      rw [ih]
      omega

private lemma packed_size (m ell width : Nat) (base : RuntimeCtx .quantum) (count : Nat) :
    (Recycling.ClassicalFrame.allocatePacked m ell width base count).size = 2 * count + 1 := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      change 1 + 1 + (Recycling.ClassicalFrame.allocatePacked m ell width
        (RuntimeResults.next m ell width base) count).size = 2 * (count + 1) + 1
      rw [ih]
      omega

variable [configuration : Configuration]

private lemma batch_size (base : RuntimeCtx .quantum) (N : Nat) :
    (Recycling.ClassicalFrame.allocateBatch base N).size = 2 * membersPerBatch + 7 := by
  change 1 + 3 + (1 + (Recycling.ClassicalFrame.allocatePacked
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (Recycling.ClassicalFrame.sampled base N) membersPerBatch).size + 1) =
      2 * membersPerBatch + 7
  rw [packed_size]
  omega

private lemma batches_size (base : RuntimeCtx .quantum) (N count : Nat) :
    (Recycling.ClassicalFrame.allocateBatches N base count).size =
      1 + count * (2 * membersPerBatch + 8) := by
  induction count generalizing base with
  | zero =>
      change 1 = 1 + 0 * (2 * membersPerBatch + 8)
      rw [Nat.zero_mul, Nat.add_zero]
  | succ count ih =>
      change 1 + (Recycling.ClassicalFrame.allocateBatch base N).size +
        (Recycling.ClassicalFrame.allocateBatches N
          (Recycling.ClassicalFrame.batch base N) count).size =
            1 + (count + 1) * (2 * membersPerBatch + 8)
      rw [batch_size, ih]
      ring

/-- All real operands, per-batch source/results and the final selected cell are stored. -/
lemma allocate_size (base : RuntimeCtx .quantum) (N count : Nat) :
    (allocate base N count).size = 13 + count * (2 * membersPerBatch + 8) := by
  have operands : (RetainedCells.allocate (model := Model) base (operandShapes N)).size = 9 :=
    retainedCells_size (model := Model) base (operandShapes N)
  have retained : (Recycling.ClassicalFrame.allocateBatches N (operandContext base N) count).size =
      1 + count * (2 * membersPerBatch + 8) :=
    batches_size (operandContext base N) N count
  change 1 + (RetainedCells.allocate (model := Model) base (operandShapes N)).size +
    (1 + (Recycling.ClassicalFrame.allocateBatches N (operandContext base N) count).size + 1) = _
  rw [operands, retained]
  omega

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
