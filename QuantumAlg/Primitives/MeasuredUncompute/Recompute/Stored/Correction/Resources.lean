/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Correction
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources

/-!
# Actual complete-mask copies and clears in the fixed stored correction

The two existing paid schedules retain their actual path resources. Native
compute and its literal dagger have zero classical-operation weight. Empty words
still pay both real clears in each schedule, with no arithmetic-width premise.
-/

namespace QuantumAlg.MeasuredUncompute

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
  (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
  (saved : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (saved.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- The actual native/paid/native schedule charges every copy and both scratch clears. -/
lemma StoredRecompute.code_classical_weight
    (path : (StoredRecompute.code (services := services) physical sameWires compute
      computed mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredRecompute.code physical sameWires compute computed mask scratch).resourcePool
        path) = width + 2 := by
  unfold StoredRecompute.code StoredRecompute.tailCode at path ⊢
  rw [StoredBits.classicalWeight_seq (services := services),
    StoredBits.classicalWeight_seq (services := services)]
  simp only [StoredRecompute.nativeCode, StoredBits.pure_classical_weight, zero_add, add_zero]
  exact StoredPhase.code_classical_weight physical sameWires computed mask scratch path.2.1

/-- Both actual feedback schedules charge their complete copies and clears on every path. -/
lemma StoredCorrection.code_classical_weight
    (path : (StoredCorrection.code (services := services) physical sameWires compute
      computed control saved different mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredCorrection.code physical sameWires compute computed control saved different
        mask scratch).resourcePool path) = 2 * (width + 2) := by
  unfold StoredCorrection.code at path ⊢
  rw [StoredBits.classicalWeight_seq (services := services),
    StoredRecompute.code_classical_weight physical sameWires compute computed mask scratch,
    StoredControlledPhase.code_classical_weight physical sameWires control saved different
      mask scratch]
  omega

end

end QuantumAlg.MeasuredUncompute
