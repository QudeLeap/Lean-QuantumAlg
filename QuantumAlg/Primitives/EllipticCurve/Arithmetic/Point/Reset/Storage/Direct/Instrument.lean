/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Matrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Reference.Factor
import all QuantumAlg.Core.Execution.Instrument.Basic

/-! # The actual fixed reset supplies the exact original measured local instrument -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Reset.Storage.ResultFrame

open Execution EncodedBit.WindowLookup Gate.ClassicalMask
open scoped BigOperators Kronecker

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {ctx : RuntimeCtx .quantum} {width : Nat} {Data : Type}
  {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}
  (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
  (physical : QubitLayout encoding.width) (sameWires : physical.toQuantum.wires =
    ctx.quantumLayout.wires)
  (word : EncodedBit.Word encoding width) (distinct : Function.Injective (fun index =>
    (word.bit index).wire))

private abbrev Outcome :=
  (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires word frame.output)).Path

private def localRecord (store : Store ctx)
    (path : Outcome (oracles := oracles) (services := services) frame physical sameWires word) :
    Store ctx × (frame.directReset (oracles := oracles) (services := services)
      owned physical sameWires word distinct).Path :=
  let measured := Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires word frame.output) store path
  let packed := MaskParity.instructionStep (oracles := oracles) (services := services)
    (resultPackOp frame.output frame.mask) measured
  (packed.1, ((), (path, (packed.2, outcomeSelectedPath owned frame.output frame.outputDistinct
    oracles BitWord.model services packed.1))))

private lemma tensor_reference {Local Reference : Register} (operator : HilbertOperator Local) :
    operator ⊗ₖ (1 : HilbertOperator Reference) =
      Instrument.referenceLift Reference operator := by
  ext row column
  rw [Matrix.kronecker_apply]
  by_cases same : row.2 = column.2
  · simp only [Instrument.referenceLift, Matrix.one_apply, ite_eq_left same]
  · simp only [Instrument.referenceLift, Matrix.one_apply, ite_eq_right same]

/-- The measured systems, packed Store, native mask and all retained paths are the actual ones. -/
def instrument
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    Instrument (frame.directReset owned physical sameWires word distinct)
      (Outcome (oracles := oracles) (services := services) frame physical sameWires word)
        environment where
  record := localRecord frame owned physical sameWires word distinct
  operator store path := measuredWordLocalKraus physical sameWires word distinct
    frame.output frame.mask store path environment.quantum
  blocks := by
    intro Reference History _ state result
    ext row column
    rw [frame.directReset_block_matrix owned physical sameWires word distinct environment state
      result]
    simp only [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro original _
    apply Finset.sum_congr rfl
    intro path _
    have actual := frame.directWordKraus_eq (services := services) owned physical sameWires word
      distinct sameTargets original.1 path environment.quantum Reference
    rw [actual, measuredWordKraus_tensor_reference, tensor_reference]
    have recordEq :
        frame.directWordRecord owned physical sameWires word distinct original path =
          Instrument.retainedRecord (services := services)
            (localRecord frame owned physical sameWires word distinct) original path := rfl
    rw [recordEq]
    by_cases selected : Instrument.retainedRecord (services := services)
        (localRecord frame owned physical sameWires word distinct) original path = result
    · rw [ite_eq_left selected, ite_eq_left selected]
    · rw [ite_eq_right selected, ite_eq_right selected]
      rfl

end

end Reset.Storage.ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
