/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Hadamard
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-! # Complete original-word reset preserves parallel H and correction layers -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
namespace ResultFrame
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask

variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data} {oracles : OracleModel} {services : ClassicalOracleModel}

lemma directReset_quantumTime_le (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (path : (frame.directReset (oracles := oracles) (services := services)
      owned physical same word distinct).Path) :
    (frame.directReset (oracles := oracles) (services := services)
      owned physical same word distinct).quantumTime path ≤ 2 := by
  unfold directReset at path ⊢
  rcases path with ⟨head, measured, packed, corrected⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have h : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false) (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical oracles word distinct))).quantumTime head ≤ 1 := by
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout same
        (wordHadamardProgram physical oracles word distinct)).eventDepth BitWord.model services) ≤ 1
    rw [unitaryOfEqualWires_depth,
      UnitaryCircuit.unitaryCircuit_quantumDuration_classical_context,
      wordHadamardProgram_quantumTime]
    split <;> omega
  have m : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical same word frame.output)).quantumTime measured = 0 := by
    unfold Circuit.quantumTime
    rw [Circuit.measurementSequence_depth]
    simp only [Circuit.zEvent, Resource.Event.quantumDuration, List.map_const', List.sum_replicate,
      smul_zero]
  have p : (MaskParity.instruction (oracles := oracles) (services := services)
      (resultPackOp frame.output frame.mask)).quantumTime packed = 0 :=
    rfl
  have c := frame.correction_quantumTime_le owned oracles BitWord.model services corrected
  omega
end
end ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
