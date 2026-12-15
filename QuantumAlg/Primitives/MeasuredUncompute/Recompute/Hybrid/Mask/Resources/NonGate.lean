/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources.NonGate

/-! # Both polarities charge the complete mask and its scratch updates -/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask

noncomputable section

open Execution EncodedBit
open AlgorithmGate (NonGateBound)

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allocate : Bool}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

lemma phase_nonGate (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit) :
    NonGateBound (phaseCode (services := services) physical sameWires word mask scratch allocate)
      (StoredBits.maskReadEnvelope services width) :=
  StoredBits.code_nonGateBound _ _ _

lemma negative_nonGate (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit) :
    NonGateBound (negativeCode (services := services) physical sameWires control word different
      mask scratch allocate) (StoredBits.maskReadEnvelope services width) := by
  unfold negativeCode tailCode flipCode positiveCode
  exact NonGateBound.after_zero (NonGateBound.pure _)
    (NonGateBound.before_zero (StoredBits.code_nonGateBound _ _ _) (NonGateBound.pure _))

end

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask
