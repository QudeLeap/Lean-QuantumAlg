/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.NonGate.Lookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.NonGate.Local
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Scope
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Core.Base.Accounting.OracleWeight

/-! # The fixed native loader pays exactly one kind of nongate instruction -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev ClosedLookupModel :=
  ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model .empty

/-- One actual copying operation for each bit in every independently enumerated row. -/
def scopedCopyEnvelope (addressWidth wordWidth : Nat) : ResourcePool ClosedLookupModel :=
  ResourcePool.singleton (.classicalOperation (.bit .copy)) (2 * (2 ^ addressWidth * wordWidth))

private def coordinateWeight (focus : Resource.Event ClosedLookupModel) : NonGateWeights where
  operations label :=
    if Resource.Event.classicalOperation (model := ClosedLookupModel) label = focus then 1 else 0
  prepares dim :=
    if Resource.Event.preparation (model := ClosedLookupModel) dim = focus then 1 else 0
  measures dim :=
    if Resource.Event.measurement (model := ClosedLookupModel) dim = focus then 1 else 0

private lemma weight_indicator (focus : Resource.Event ClosedLookupModel)
    (valid : AlgorithmGate.nonGateEvent focus) (event : Resource.Event ClosedLookupModel) :
    (coordinateWeight focus).weight event = if event = focus then 1 else 0 := by
  cases event with
  | oracle impossible => cases impossible
  | classicalQuery impossible => cases impossible
  | gate coordinate =>
    have different : Resource.Event.gate (model := ClosedLookupModel) coordinate ≠ focus := by
      intro same
      subst focus
      exact valid
    simp [NonGateWeights.weight, different]
  | classicalOperation _ | preparation _ | measurement _ => rfl

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (height : Nat)

/-- No unlisted native nongate event can occur in the actual closed paid loader. -/
lemma scopedCode_nonGatePool_le
    (path : (scopedCode (oracles := .empty) (services := .empty) source frame target physical
      sameWires placement height).Path) :
    AlgorithmGate.nonGateEnvelope ((scopedCode source frame target physical
      sameWires placement height).resourcePool path) ≤
    AlgorithmGate.nonGateEnvelope (scopedCopyEnvelope addressWidth wordWidth) := by
  classical
  apply ResourcePool.le_iff_count.mpr
  intro focus
  rw [AlgorithmGate.count_nonGateEnvelope, AlgorithmGate.count_nonGateEnvelope]
  by_cases ordinary : AlgorithmGate.nonGateEvent focus
  · simp only [ite_eq_left ordinary]
    let weights := coordinateWeight focus
    have priced := scopedCode_otherCost_le weights (oracles := .empty) (services := .empty)
      source frame target physical sameWires placement height path
    rw [ResourcePool.weightedCount_eq_count_of_indicator weights.weight focus
      (weight_indicator focus ordinary)] at priced
    unfold scopedCopyEnvelope
    rw [ResourcePool.count_singleton]
    by_cases equal : Resource.Event.classicalOperation (model := ClosedLookupModel) (.bit .copy) =
      focus
    · simpa only [equal, ite_true, coordinateWeight, weights, Nat.mul_one] using priced
    · simpa only [ite_eq_right equal, coordinateWeight, weights, Nat.mul_zero] using priced
  · simp only [ite_eq_right ordinary, le_rfl]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
