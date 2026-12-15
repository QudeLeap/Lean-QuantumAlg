/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty
import all QuantumAlg.Algorithms.Factoring.RSA.Configuration
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member.Size
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Allocation
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Results
import Lean.Elab.Tactic.Omega

/-! # Complete literal size of the original finite measured RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Program

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU

noncomputable section

private def sourceLimit (N : Nat) : Nat := 100 * modulusBits N + 394

private lemma source_size {ctx : RuntimeCtx .quantum} (N : Nat)
    (sample : CWriteRef ctx (.bits (residueSamplingBits N)))
    (parameter : CWriteRef ctx (ParameterShape N)) :
    (source N sample parameter).size = sourceLimit N := by
  have draw :
      (ShorStyle.Canonical.Sampler.PackedSample.draw (model := MeasuredRSAModel) N sample).size =
        2 := rfl
  have fitted := ShorStyle.Canonical.Sampler.Retained.program_size (model := MeasuredRSAModel)
    N (FirstAccepted.cellRead sample) parameter
  rw [source, Circuit.circuit_seq_size, draw, fitted]
  unfold sourceLimit EkeraHastadStyle.Canonical.modulusBits
  omega

private lemma packedAllocation_size (m ell width : Nat) (base : RuntimeCtx .quantum) (count : Nat) :
    (Recycling.ClassicalFrame.allocatePacked m ell width base count).size = 2 * count + 1 := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
      change 1 + 1 +
        (Recycling.ClassicalFrame.allocatePacked m ell width
          (RuntimeResults.next m ell width base) count).size = _
      rw [ih]
      omega

private lemma six_part_size {model : ExecutionModel}
    {ctx₀ ctx₁ ctx₂ ctx₃ ctx₄ ctx₅ ctx₆ : RuntimeCtx model.kind}
    (first : Circuit model ctx₀ ctx₁) (second : Circuit model ctx₁ ctx₂)
    (third : Circuit model ctx₂ ctx₃) (fourth : Circuit model ctx₃ ctx₄)
    (fifth : Circuit model ctx₄ ctx₅) (sixth : Circuit model ctx₅ ctx₆) :
    (first.seq (second.seq (third.seq (fourth.seq (fifth.seq sixth))))).size =
      1 + first.size +
        (1 + second.size + (1 + third.size + (1 + fourth.size + (1 + fifth.size + sixth.size)))) :=
  rfl


private lemma six_part_size_le {a b c d e f aMax bMax cMax dMax eMax fMax : Nat}
    (ha : a ≤ aMax) (hb : b ≤ bMax) (hc : c ≤ cMax)
    (hd : d ≤ dMax) (he : e ≤ eMax) (hf : f ≤ fMax) :
    1 + a + (1 + b + (1 + c + (1 + d + (1 + e + f)))) ≤
      aMax + bMax + cMax + dMax + eMax + fMax + 5 := by
  omega

variable [configuration : Configuration]

private def allocatedLimit (count : Nat) : Nat := 3 + count * (2 * membersPerBatch + 8)

private def membersLimit (N : Nat) : Nat :=
  1 + membersPerBatch * (ProductDispatch.Member.codeSizeLimit N + 1)

private def recoveryLimit (N : Nat) : Nat :=
  LatticeFixedBatchRecoveryMachine.originalRecoverySizeLimit N configuration.additionalMembers

private def batchLimit (N : Nat) : Nat := 1 + membersLimit N + recoveryLimit N

private def nextLimit (N : Nat) : Nat := 1 + sourceLimit N + batchLimit N

/-- Count every actual member alternative, concrete batch, retained cell and terminal selection. -/
def codeSizeLimit (N : Nat) : Nat → Nat
  | 0 => 1
  | later + 1 =>
      allocatedLimit (later + 1) + sourceLimit N +
        ShortDLP.CompiledMAU.Recycling.Measured.prepareSizeLimit
          (shortLogBits N) (tradeoffBits N) (arithmeticBits N) +
        batchLimit N + (1 + later * (nextLimit N + 1)) + (10 * (later + 1) + 6) + 5

private lemma allocateBatch_size (base : RuntimeCtx .quantum) (N : Nat) :
    (Recycling.ClassicalFrame.allocateBatch base N).size = 2 * membersPerBatch + 7 := by
  change 1 + 3 + (1 +
    (Recycling.ClassicalFrame.allocatePacked (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (Recycling.ClassicalFrame.sampled base N) membersPerBatch).size + 1) = _
  rw [packedAllocation_size]
  omega

private lemma allocateBatches_size (N : Nat) (base : RuntimeCtx .quantum) (count : Nat) :
    (Recycling.ClassicalFrame.allocateBatches N base count).size =
       1 + count * (2 * membersPerBatch + 8) := by
  induction count generalizing base with
  | zero =>
      have empty : (Recycling.ClassicalFrame.allocateBatches N base 0).size = 1 := rfl
      simpa only [Nat.zero_mul, Nat.add_zero] using empty
  | succ count ih =>
      have syntaxSize : (Recycling.ClassicalFrame.allocateBatches N base (count + 1)).size =
          1 + (Recycling.ClassicalFrame.allocateBatch base N).size +
            (Recycling.ClassicalFrame.allocateBatches N
              (Recycling.ClassicalFrame.batch base N) count).size := rfl
      rw [syntaxSize, allocateBatch_size, ih, Nat.add_mul, Nat.one_mul]
      omega

private lemma allocated_size (base : RuntimeCtx .quantum) (N count : Nat) :
    (Recycling.ClassicalFrame.allocate base N count).size = allocatedLimit count := by
  change 1 + (Recycling.ClassicalFrame.allocateBatches N base count).size + 1 = _
  rw [allocateBatches_size]
  unfold allocatedLimit
  omega

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma batch_size_le (input : Input N) (count : Nat) (batch : Fin count) :
    (batchBody base noQuantum N input count batch).size ≤ batchLimit N := by
  have measured : (members base noQuantum N input count batch).size ≤ membersLimit N :=
    Circuit.forRange_size_le membersPerBatch (ProductDispatch.Member.codeSizeLimit N)
      (member base noQuantum N input count batch)
      (ProductDispatch.Member.code_size_le base noQuantum N count input batch)
  have recovery : (recover base noQuantum N input count batch).size ≤ recoveryLimit N :=
    LatticeFixedBatchRecoveryMachine.originalInto_size_le (model := MeasuredRSAModel) input
      (FirstAccepted.cellRead (bankWrite base noQuantum N count
        (Recycling.ClassicalFrame.parameterRef base N count batch)))
      (terminals base noQuantum N count batch)
      (bankWrite base noQuantum N count (Recycling.ClassicalFrame.factorRef base N count batch))
  rw [batchBody, Circuit.circuit_seq_size]
  unfold batchLimit
  omega

private lemma next_size_le (input : Input N) (count : Nat) (batch : Fin count) :
    (nextBatch base noQuantum N input count batch).size ≤ nextLimit N := by
  have body := batch_size_le base noQuantum N input count batch
  rw [nextBatch, Circuit.circuit_seq_size, nextSource, source_size]
  unfold nextLimit
  omega

private lemma firstSource_size_eq (count : Nat) :
    (firstSource base N count).size = sourceLimit N :=
  source_size N (Recycling.ClassicalFrame.sampleRef base N (count + 1) 0)
    (Recycling.ClassicalFrame.parameterRef base N (count + 1) 0)

private def sizeInitialBank (count : Nat) :
    Circuit MeasuredRSAModel (Recycling.ClassicalFrame.context base N (count + 1))
      (readyContext base noQuantum N (count + 1)) :=
  ShortDLP.CompiledMAU.Recycling.Measured.prepare
    (Recycling.ClassicalFrame.context base N (count + 1))
    (Recycling.ClassicalFrame.frameNoQuantum base noQuantum N (count + 1))
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat

private def sizeLaterBatches (input : Input N) (count : Nat) :
    Circuit MeasuredRSAModel (readyContext base noQuantum N (count + 1))
      (readyContext base noQuantum N (count + 1)) :=
  Circuit.forRange count fun index => nextBatch base noQuantum N input (count + 1) index.succ

private lemma positive_size_eq (input : Input N) (count : Nat) :
    (positiveCode base noQuantum N input count).size =
      1 + (Recycling.ClassicalFrame.allocate base N (count + 1)).size +
        (1 + (firstSource base N count).size +
          (1 + (sizeInitialBank base noQuantum N count).size +
            (1 + (batchBody base noQuantum N input (count + 1) 0).size +
              (1 + (sizeLaterBatches base noQuantum N input count).size +
                (select base noQuantum N (count + 1)).size)))) :=
  six_part_size (Recycling.ClassicalFrame.allocate base N (count + 1))
    (firstSource base N count) (sizeInitialBank base noQuantum N count)
    (batchBody base noQuantum N input (count + 1) 0)
    (sizeLaterBatches base noQuantum N input count) (select base noQuantum N (count + 1))

/-- The original run fits the independent syntax limit at every configured batch count. -/
lemma run_size_le (input : Input N) (count : Nat) :
    (run base noQuantum N input count).code.size ≤ codeSizeLimit N count := by
  cases count with
  | zero =>
      change (1 : Nat) ≤ 1
      exact le_rfl
  | succ count =>
      have initial : (sizeInitialBank base noQuantum N count).size ≤
          ShortDLP.CompiledMAU.Recycling.Measured.prepareSizeLimit
            (shortLogBits N) (tradeoffBits N) (arithmeticBits N) :=
        ShortDLP.CompiledMAU.Recycling.Measured.prepare_size_le
          (Recycling.ClassicalFrame.context base N (count + 1))
          (Recycling.ClassicalFrame.frameNoQuantum base noQuantum N (count + 1))
          (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat
      have first := batch_size_le base noQuantum N input (count + 1) 0
      have later : (sizeLaterBatches base noQuantum N input count).size ≤
          1 + count * (nextLimit N + 1) :=
        Circuit.forRange_size_le count (nextLimit N)
          (fun index => nextBatch base noQuantum N input (count + 1) index.succ)
          (fun index => next_size_le base noQuantum N input (count + 1) index.succ)
      have selection : (select base noQuantum N (count + 1)).size = 10 * (count + 1) + 6 :=
        FirstAccepted.Direct.Optional.Allocation.into_size (model := MeasuredRSAModel)
          (fun batch => FirstAccepted.cellRead (bankWrite base noQuantum N (count + 1)
            (Recycling.ClassicalFrame.factorRef base N (count + 1) batch)))
          (bankWrite base noQuantum N (count + 1)
            (Recycling.ClassicalFrame.selectedRef base N (count + 1)))
      change (positiveCode base noQuantum N input count).size ≤ _
      exact (positive_size_eq base noQuantum N input count).le.trans
        (six_part_size_le (allocated_size base N (count + 1)).le
          (firstSource_size_eq base N count).le initial first later selection.le)

end

end QuantumAlg.Factoring.RSA.Measured.Program
