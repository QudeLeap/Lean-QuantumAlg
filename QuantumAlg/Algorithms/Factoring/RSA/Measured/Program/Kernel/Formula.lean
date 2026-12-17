/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Source.Values
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.Selection
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Distribution
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program
import all QuantumAlg.Core.Execution.Reference.Kernel

/-!
# The original complete parent and chronological RSA kernels

The mathematical Store kernels retain the original source, both measured streams,
complete all-pairs recovery, and first-present factor projection.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Program

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
  (base : RuntimeCtx .quantum) (N : Nat)

/-- Original terminal Born probabilities transport the real packed destination in the parent. -/
def memberParentReferenceKernel (count : Nat) (batch : Fin count) (index : Fin membersPerBatch)
    (weight : Store (Recycling.ClassicalFrame.context base N count) → ℂ)
    (stored : Store (Recycling.ClassicalFrame.context base N count)) : ℂ :=
  ∑ terminal : Fin (measurementBits N) → Bool,
    ((selectedOutcomePMF
      (stored.read
        (FirstAccepted.cellRead (Recycling.ClassicalFrame.parameterRef base N count batch)))
      terminal).toReal : ℂ) *
        weight (stored.write (Recycling.ClassicalFrame.packedRef base N count batch index)
          (.bits terminal))

/-- Actual member kernels compose in their original increasing sample order. -/
def membersParentReferenceKernel (count : Nat) (batch : Fin count)
    (weight : Store (Recycling.ClassicalFrame.context base N count) → ℂ) :
    Store (Recycling.ClassicalFrame.context base N count) → ℂ :=
  Circuit.forRangeReferenceKernel membersPerBatch
    (memberParentReferenceKernel base N count batch) weight

section Batch

variable (count : Nat)

/-- Original packed destinations are the exact structural operands of the real recovery. -/
def parentTerminals (batch : Fin count) :
    LatticePairRecoveryBatch.Terminals (Recycling.ClassicalFrame.context base N count) N
      Configuration.additionalMembers :=
  fun index => FirstAccepted.cellRead (Recycling.ClassicalFrame.packedRef base N count batch index)

/-- The original complete all-pairs value is written into its own parent factor destination. -/
def recoveryParentStore (batch : Fin count)
    (stored : Store (Recycling.ClassicalFrame.context base N count)) :
    Store (Recycling.ClassicalFrame.context base N count) :=
  stored.write (Recycling.ClassicalFrame.factorRef base N count batch)
    (LatticeFixedBatchRecoveryMachine.batchValue
      (sourceStoredSample
        (FirstAccepted.cellRead (Recycling.ClassicalFrame.sampleRef base N count batch)) stored)
      (parentTerminals base N count batch) stored)

/-- Real configured member kernels precede the same original complete recovery write. -/
def batchBodyParentReferenceKernel (batch : Fin count)
    (weight : Store (Recycling.ClassicalFrame.context base N count) → ℂ) :
    Store (Recycling.ClassicalFrame.context base N count) → ℂ :=
  membersParentReferenceKernel base N count batch
    (fun stored => weight (recoveryParentStore base N count batch stored))

/-- A later actual batch draws its source after the preceding complete bank execution. -/
def nextBatchParentReferenceKernel (batch : Fin count)
    (weight : Store (Recycling.ClassicalFrame.context base N count) → ℂ)
    (stored : Store (Recycling.ClassicalFrame.context base N count)) : ℂ :=
  ∑ value : Fin (2 ^ residueSamplingBits N),
    (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
      batchBodyParentReferenceKernel base N count batch weight
        (sourceStore N (Recycling.ClassicalFrame.sampleRef base N count batch)
          (Recycling.ClassicalFrame.parameterRef base N count batch) stored value)

end Batch

/-- Every later actual batch uses its own original fresh-source parent kernel in order. -/
def laterBatchesParentReferenceKernel (laterCount : Nat)
    (weight : Store (Recycling.ClassicalFrame.context base N (laterCount + 1)) → ℂ) :
    Store (Recycling.ClassicalFrame.context base N (laterCount + 1)) → ℂ :=
  Circuit.forRangeReferenceKernel laterCount
    (fun index => nextBatchParentReferenceKernel base N (laterCount + 1) index.succ) weight

/-- The actual first batch, complete later suffix and native selector transport the final weight. -/
def tailParentReferenceKernel (laterCount : Nat)
    (weight : Store (Recycling.ClassicalFrame.context base N (laterCount + 1)) → ℂ) :
    Store (Recycling.ClassicalFrame.context base N (laterCount + 1)) → ℂ :=
  batchBodyParentReferenceKernel base N (laterCount + 1) 0
    (laterBatchesParentReferenceKernel base N laterCount
      (fun stored => weight (parentSelectionStore base N (laterCount + 1) stored)))

/-- Exact native source kernel on its unchanged complete parent frame. -/
def sourceParentReferenceKernel (count : Nat) (batch : Fin count)
    (weight : Store (Recycling.ClassicalFrame.context base N count) → ℂ)
    (stored : Store (Recycling.ClassicalFrame.context base N count)) : ℂ :=
  ∑ value : Fin (2 ^ residueSamplingBits N),
    (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
      weight (sourceStore N (Recycling.ClassicalFrame.sampleRef base N count batch)
        (Recycling.ClassicalFrame.parameterRef base N count batch) stored value)

/-- The original source draw acts on the actual initialized complete classical parent frame. -/
def positiveParentReferenceKernel (laterCount : Nat)
    (weight : Store (Recycling.ClassicalFrame.context base N (laterCount + 1)) → ℂ)
    (original : Store base) : ℂ :=
  sourceParentReferenceKernel base N (laterCount + 1) 0
    (tailParentReferenceKernel base N laterCount weight)
    (Recycling.ClassicalFrame.pushStore base N (laterCount + 1) original)

end

end QuantumAlg.Factoring.RSA.Measured.Program
