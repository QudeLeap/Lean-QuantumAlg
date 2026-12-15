/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources
import all QuantumAlg.Core.Execution.Measurement.Sequence

/-! # One real packed-mask operation in the complete original-word reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
namespace ResultFrame
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask
variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}

lemma directReset_classical_weight (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (path : (frame.directReset (oracles := .empty) (services := services)
      owned physical same word distinct).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((frame.directReset (oracles := .empty) (services := services)
        owned physical same word distinct).resourcePool path) = 1 := by
  unfold directReset at path ⊢
  rcases path with ⟨head, measured, packed, corrected⟩
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    StoredWordInput.classicalWeight_seq, StoredWordInput.pure_classical_weight]
  have measuredZero : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
        (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
        (resultReadouts physical same word frame.output)).resourcePool measured) = 0 := by
    rw [Circuit.resourcePool, Circuit.measurementSequence_eventTrace,
      ResourcePool.weightedCount_ofList]
    simp only [List.map_map, Function.comp_def, Circuit.zEvent,
      Resource.Event.classicalOperationWeight, List.map_const', List.sum_replicate, smul_zero]
  have packedOne : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((MaskParity.instruction (oracles := .empty) (services := services)
        (resultPackOp frame.output frame.mask)).resourcePool packed) = 1 := rfl
  have correctedZero : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((frame.correction owned .empty BitWord.model services).resourcePool corrected) = 0 := by
    obtain ⟨selected, _bound, pool⟩ := frame.correction_resourcePool
      owned .empty BitWord.model services corrected
    rw [pool, ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_singleton]
    rfl
  rw [measuredZero, packedOne, correctedZero]
end
end ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
