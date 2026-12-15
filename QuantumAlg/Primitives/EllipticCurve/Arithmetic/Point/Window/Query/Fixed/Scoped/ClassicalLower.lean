/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Lower
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Resources

/-! # A classical work floor on the actual scoped query path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Gate.ClassicalMask

noncomputable section

local notation "ClassicalCount" =>
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private lemma parityCount_le_unlookup_classicalCost
    (path : (unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).Path) :
    2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * wordWidth + 1) ≤
      ClassicalCount ((unlookup parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate).resourcePool path) := by
  unfold unlookup at path ⊢
  rw [StoredWordInput.classicalWeight_seq]
  have rows := FixedUnlookup.parityCount_le_restoration_classicalCost _ _ _ _ _ _ _ _ _ path.2
  exact rows.trans (Nat.le_add_left _ _)

/-- The fixed loaded copies and complete parity rows contribute on every actual query path. -/
lemma classicalFloor_le_scoped_classicalOperations
    (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (scopedCircuit (services := services) parameters bank wholeBank parityRoles
      parityDistinct outputDistinct outputSeparate body).Path) :
    2 * 2 ^ (highRemaining + lowWidth) * wordWidth +
        2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * wordWidth + 1) ≤
      ClassicalCount ((scopedCircuit parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate body).resourcePool path) := by
  have copies := FixedLookup.copyCount_le_scopedCode_classicalCost (oracles := .empty)
    (services := services) parameters.source parameters.lookup
    (parameters.frame.cycleTarget parameters.lookup parameters.outsideAddress
      parameters.outsideStack)
    parameters.physical parameters.sameWires (resultTarget parameters bank wholeBank)
    parameters.height path.1
  have rows := parityCount_le_unlookup_classicalCost (services := services) parameters bank
    wholeBank parityRoles parityDistinct outputDistinct outputSeparate path.2.2
  rw [scoped_resourcePool, ResourcePool.weightedCount_add, ResourcePool.weightedCount_add]
  exact Nat.add_le_add copies (rows.trans (Nat.le_add_left _ _))

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
