/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.StoredBits
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code

/-! # Reference naturality of actual full-mask hybrid recomputation

Both independently fixed arithmetic children retain their real paths. The paid
full-mask schedules keep both scratch clears and all original copy/selection
records. The two original negative-control flips enclose the whole actual
stored schedule [dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}

namespace Mask

/-- The actual complete phase schedule retains all dirty scratch and full mask records. -/
private lemma phaseCode_reference_natural (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (environment : (StoredBits.model services).Environment) :
    ReferenceNatural (phaseCode physical sameWires word mask scratch
      (allowAllocation := allowAllocation)) environment := by
  exact StoredBits.code_reference_natural (StoredPhase.native physical sameWires word)
    (StoredPhase.inputs mask) scratch environment (allowAllocation := allowAllocation)

/-- Both real negative-control flips and the full paid controlled phase keep complete paths. -/
private lemma negativeCode_reference_natural (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (environment : (StoredBits.model services).Environment) :
    ReferenceNatural (negativeCode physical sameWires control word different mask scratch
      (allowAllocation := allowAllocation)) environment := by
  unfold negativeCode tailCode
  refine (unitary_reference_natural
    (StoredPhase.nativeAt physical sameWires ((GateSpec.x control).program physical .empty))
      environment).seq ?_
  exact (StoredBits.code_reference_natural
    (StoredControlledPhase.native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch environment (allowAllocation := allowAllocation)).seq
      (unitary_reference_natural
        (StoredPhase.nativeAt physical sameWires ((GateSpec.x control).program physical .empty))
          environment)

end Mask

/-- The two actual fixed arithmetic children supply covariance for this original chronology. -/
private lemma code_reference_natural (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
    (saved : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (saved.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (forward reverse : Circuit (StoredBits.model services) ctx ctx allowAllocation)
    (environment : (StoredBits.model services).Environment)
    (forwardNatural : ReferenceNatural forward environment)
    (reverseNatural : ReferenceNatural reverse environment) :
    ReferenceNatural
      (code physical sameWires computed control saved different mask scratch forward reverse)
      environment := by
  unfold code first last
  exact (forwardNatural.seq
    (Mask.phaseCode_reference_natural physical sameWires computed mask scratch environment)).seq
      (reverseNatural.seq
        (Mask.negativeCode_reference_natural physical sameWires control saved different
          mask scratch environment))

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid
