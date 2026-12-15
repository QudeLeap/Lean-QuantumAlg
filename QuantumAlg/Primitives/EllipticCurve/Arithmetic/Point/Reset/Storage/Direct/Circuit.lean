/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Pack
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout

/-!
# Actual H, measured writes, paid packing, and direct parallel outcome corrections

The prefix is the original physical H layer and ordered MZ writes. Packing
still materializes the full original mask. The final stage reads the same
independent finite-two outcome cells with fixed X/identity arms. Its complete
real parallel path is retained alongside every prefix path and old record.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask

noncomputable section

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- The complete actual reset uses the old paid prefix and the fixed parallel outcome tree. -/
def directReset (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire)) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (Circuit.unitary (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordHadamardProgram physical oracles word distinct))).seq
    ((Circuit.measurementSequence (resultReadouts physical sameWires word frame.output)).seq
      ((MaskParity.instruction (resultPackOp frame.output frame.mask)).seq
        (frame.correction owned oracles BitWord.model services)))

/-- The actual direct mask reads every finite outcome in the real packed postmeasurement Store. -/
def directWordCorrection (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width) (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path)
    (environment : oracles.Interpretation) : UnitaryOperator ctx.register :=
  owned.nativeMaskOperator environment
    (frame.outcomeBits (measuredWordFinalStore (oracles := oracles) (services := services)
      physical sameWires word frame.output frame.mask store path))

/-- Every old record and complete actual measurement, pack, and correction path is retained. -/
def directWordRecord (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    {History : Type} (entry : Store ctx × (services.HiddenState × History))
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path) :
    Store ctx × (services.HiddenState × (History ×
      (frame.directReset (oracles := oracles) (services := services)
        owned physical sameWires word distinct).Path)) :=
  let measured := Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires word frame.output) entry.1 path
  let packed := MaskParity.instructionStep (oracles := oracles) (services := services)
    (resultPackOp frame.output frame.mask) measured
  (packed.1, (entry.2.1, (entry.2.2,
    ((), (path, (packed.2, outcomeSelectedPath owned frame.output frame.outputDistinct
      oracles BitWord.model services packed.1))))))

/-- Direct and packed corrections agree as full matrices on every actual prefix record. -/
lemma directWordCorrection_matrix (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    (store : Store ctx)
    (path : (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path)
    (environment : oracles.Interpretation) :
    frame.directWordCorrection (services := services) owned physical sameWires word
        store path environment =
      (measuredWordCorrection (services := services) physical sameWires word distinct
        frame.output frame.mask store path).matrix environment :=
  frame.packedCorrection_matrix owned physical sameWires word distinct sameTargets oracles
    environment (Circuit.writeMeasurementPath (gates := AlgorithmGate.model) (oracles := oracles)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output) store path)

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
