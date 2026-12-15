/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout.Counts
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Actual complete direct reset native gate bounds -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
namespace ResultFrame
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask
variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data} {oracles : OracleModel} {services : ClassicalOracleModel}

lemma directReset_gate_count_le (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (coordinate : AlgorithmGate.Coordinate)
    (path : (frame.directReset (oracles := oracles) (services := services)
      owned physical same word distinct).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles BitWord.model services)
      (.gate coordinate)
      ((frame.directReset (oracles := oracles) (services := services)
        owned physical same word distinct).resourcePool path) ≤
        if AlgorithmGate.Coordinate.singleQubit = coordinate then 2 * width else 0 := by
  unfold directReset at path ⊢
  rcases path with ⟨head, measured, packed, corrected⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq, placed_gate_count, resultReadouts_gate_count]
  have first := wordHadamard_gate_count (oracles := oracles) physical word distinct coordinate
  obtain ⟨selected, bounded, pool⟩ := frame.correction_resourcePool owned
    oracles BitWord.model services corrected
  have packedZero : ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate coordinate)
      ((MaskParity.instruction (oracles := oracles) (services := services)
        (resultPackOp frame.output frame.mask)).resourcePool packed) = 0 := rfl
  rw [packedZero, first, pool, ResourcePool.count_nsmul, ResourcePool.count_singleton]
  cases coordinate <;> simp_all
  omega
end
end ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
