/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Classical
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned

/-! # Reference naturality of the actual owned direct outcome reset

The final correction remains the original parallel tree controlled by every
independent finite outcome. Its exact full-state record equation retains the
real parallel path. The actual H, ordered MZ, paid pack and direct correction
therefore retain all external coherences and subnormalized conditional blocks
[dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

noncomputable section

open Execution Gate.ClassicalMask EncodedBit.WindowLookup

attribute [local instance] Classical.decEq

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The actual independent-outcome parallel correction keeps its complete original path. -/
private lemma correction_reference_natural (frame : ResultFrame ctx width)
    (target : OwnedTarget ctx width)
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) :
    ReferenceNatural (frame.correction target oracles operations services) environment := by
  intro Reference operator History _ state
  rw [correction_execute, correction_execute]
  refine (congrArg (fun current : State ctx Reference (services.HiddenState × History) =>
    current.mapClassical (fun entry =>
      (entry.1, (entry.2.1,
        (entry.2.2, outcomeSelectedPath target frame.output frame.outputDistinct
          oracles operations services entry.1)))))
    (ExecutionState.local_reference_unitary state
      (fun entry => target.nativeMaskOperator environment.quantum (frame.outcomeBits entry.1))
      operator)).trans ?_
  exact classical_unitary _ _ _

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {services : ClassicalOracleModel}

/-- Actual ordered measurement, paid packing and the real parallel tree retain full covariance. -/
private lemma directReset_reference_natural (frame : ResultFrame ctx width)
    (owned : OwnedTarget ctx width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural (frame.directReset owned physical sameWires word distinct) environment := by
  unfold directReset
  refine (unitary_reference_natural (operations := BitWord.model) (services := services)
    (allowAllocation := false)
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (wordHadamardProgram physical oracles word distinct)) environment).seq ?_
  refine (measurementSequence_reference_natural
    (resultReadouts physical sameWires word frame.output) environment).seq ?_
  exact (classical_reference_natural (gates := AlgorithmGate.model) (oracles := oracles)
    (operations := BitWord.model) (services := services) (allowAllocation := false)
    (BitWord.application (resultPackOp frame.output frame.mask)) environment).seq
      (frame.correction_reference_natural owned oracles BitWord.model services environment)

/-- The original owned target supplies the exact direct-reset program on those same systems. -/
private lemma ownedReset_reference_natural (frame : ResultFrame ctx width) (bank : OwnedBank ctx)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (positions : Fin width ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      bank.layout.wire (positions index))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ReferenceNatural
      (frame.ownedReset bank physical sameWires word distinct positions placement)
      environment := by
  exact frame.directReset_reference_natural
    (bank.placedWordTarget physical word positions placement) physical sameWires word distinct
    environment

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
