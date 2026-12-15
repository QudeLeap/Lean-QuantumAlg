/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Selector.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import Lean.Elab.Tactic.Omega

/-! # The original measured reset charges every stored fixed correction arm -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Reset.Storage.ResultFrame

open Execution EncodedBit.WindowLookup Gate.ClassicalMask

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- Exact stored size including H placement, measurement, paid packing and both X arms. -/
lemma directReset_size (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width) (sameWires : physical.toQuantum.wires =
      ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width) (distinct : Function.Injective (fun index =>
      (word.bit index).wire)) :
    (frame.directReset (oracles := oracles) (services := services)
      owned physical sameWires word distinct).size = 10 * width + 12 := by
  let h := wordHadamardProgram physical oracles word distinct
  have hSize : h.size = 2 * width + 2 := by
    unfold h wordHadamardProgram
    rw [UnitaryCircuit.unitaryCircuit_placeAt_size, Gate.HadamardLayer.circuit_size]
    omega
  have placed : (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires h)).size =
        2 * width + 4 := by
    change (SelectorFrame.placedCircuit (operations := BitWord.model) (services := services)
      physical sameWires h).size = _
    rw [SelectorFrame.placed_size, hSize]
    omega
  unfold directReset correction
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    placed, Circuit.measurementSequence_size, outcomeCorrection_size, resultReadouts,
      List.length_ofFn]
  change 1 + (2 * width + 4) + (1 + (2 * width + 1) + (1 + 1 + (6 * width + 3))) = 10 * width + 12
  omega

end

end Reset.Storage.ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
