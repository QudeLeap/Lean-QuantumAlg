/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Events

/-! # The original native unary pair and fixed paid phase use no readouts or preparations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {services : ClassicalOracleModel}
  (event : Resource.Event (.quantum AlgorithmGate.model .empty BitWord.model services))
  (notGate : ∀ coordinate, event ≠ .gate coordinate)
  (notClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)

include notClassical in
private lemma parity_count_zero (width : Nat) :
    ResourcePool.count event (RuntimeRow.parityEnvelope services width) = 0 := by
  have classical (coordinate : BitWord.model.Coordinate) :
      ResourcePool.count event (ResourcePool.singleton (.classicalOperation coordinate)) = 0 :=
    ResourcePool.count_singleton_of_ne (notClassical coordinate) 1
  have repeated (count : Nat) :
      ResourcePool.count event (ResourcePool.ofList ((List.replicate count
        [.classicalOperation (.bit .and), .classicalOperation (.bit .xor)]).flatten)) = 0 := by
    induction count with
    | zero => rfl
    | succ count ih =>
        simp only [List.replicate_succ, List.flatten_cons, ResourcePool.ofList_append,
          ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.count_add,
          classical, ResourcePool.count_zero, ih, Nat.zero_add]
  unfold RuntimeRow.parityEnvelope
  rw [ResourcePool.ofList_cons, ResourcePool.count_add, classical, repeated]

include notGate notClassical

private lemma restorationEnvelope_count_zero (width lowWidth highRemaining : Nat) :
    ResourcePool.count event (RuntimeUnlookup.restorationEnvelope services width lowWidth
      highRemaining) = 0 := by
  have gate (coordinate : AlgorithmGate.Coordinate) (count : Nat) :
      ResourcePool.count event (ResourcePool.singleton (.gate coordinate) count) = 0 :=
    ResourcePool.count_singleton_of_ne (notGate coordinate) count
  simp only [RuntimeUnlookup.restorationEnvelope, RuntimeUnlookup.unaryEnvelope,
    RuntimeUnlookup.phaseEnvelope, RuntimeUnlookup.halfEnvelope, RuntimeRow.rowEnvelope,
    SelectorFrame.hybridForkEnvelope, AlgorithmGate.gateEnvelope, ResourcePool.count_add,
    ResourcePool.count_nsmul, gate, parity_count_zero event notClassical, Nat.mul_zero,
      Nat.zero_add]

/-- Every actual full restoration path has no preparation or measurement coordinate. -/
lemma restoration_count_zero_of_nongate_nonclassical {Data : Type}
    {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
    {resultWidth lowWidth highRemaining : Nat} (frame : UnlookupFrame encoding resultWidth
      lowWidth highRemaining)
    (physical : QubitLayout encoding.width) (same : physical.toQuantum.wires =
      ctx.quantumLayout.wires)
    (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
    (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
    (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
    (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
      CInputRef ctx (.unsignedWord resultWidth))
    (path : (restoration (services := services) frame physical same placement cells distinct
      measured temporary table).Path) :
    ResourcePool.count event ((restoration frame physical same placement cells distinct
      measured temporary table).resourcePool path) = 0 := by
  have actual := (ResourcePool.le_iff_count.mp
    (restoration_pool_le frame physical same placement cells distinct measured temporary table
      path)) event
  rw [restorationEnvelope_count_zero event notGate notClassical] at actual
  exact Nat.eq_zero_of_le_zero actual

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
