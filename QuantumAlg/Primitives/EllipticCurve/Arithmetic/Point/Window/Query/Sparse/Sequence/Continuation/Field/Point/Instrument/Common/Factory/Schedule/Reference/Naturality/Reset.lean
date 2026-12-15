/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Semantics

/-! # Reference naturality of the actual measured result-word reset

The original H layer, ordered Z outputs, paid mask packing and the fixed
shared-cell correction retain their full records and external coherences. No
measurement outcome, clean-input condition or normalized branch is prescribed
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

/-- The complete original readout list retains every observed path in its actual order. -/
private lemma measurementSequence_reference_natural
    (readouts : List (ZReadout ctx))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural
      (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
        (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) readouts) environment := by
  induction readouts with
  | nil =>
      intro Reference operator History _ state
      rw [Circuit.measurementSequence, Circuit.execute_id, Circuit.execute_id]
      exact classical_unitary _ _ _
  | cons head tail inductionHypothesis =>
      change ReferenceNatural
        ((Circuit.measureZ (gates := AlgorithmGate.model) (oracles := oracles)
          (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := false) head.wire head.output).seq
            (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := oracles)
              (operations := BitWord.model) (classicalOracles := services)
              (allowAllocation := false) tail)) environment
      exact (measureZ_reference_natural (gates := AlgorithmGate.model) (oracles := oracles)
        (operations := BitWord.model) (services := services) (allowAllocation := false)
        head.wire head.output environment).seq inductionHypothesis

/-- The actual H/MZ/pack/fixed-X program retains complete reference covariance. -/
private lemma measuredResetWordCircuit_reference_natural
    {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (target : Word encoding width)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural
      (measuredResetWordCircuit physical sameWires target distinct output mask) environment := by
  unfold measuredResetWordCircuit measuredResetWordGrouped
  refine (unitary_reference_natural (operations := BitWord.model) (services := services)
    (allowAllocation := false)
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (wordHadamardProgram physical oracles target distinct)) environment).seq ?_
  refine (measurementSequence_reference_natural
    (resultReadouts physical sameWires target output) environment).seq ?_
  refine (classical_reference_natural (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (services := services) (allowAllocation := false)
    (BitWord.application (resultPackOp output mask)) environment).seq ?_
  intro Reference reference History _ state
  rw [groupedCorrection_apply, groupedCorrection_apply, ExecutionState.local_reference_unitary]
  exact classical_unitary _ _ _

end

end QuantumAlg.EncodedBit.WindowLookup
