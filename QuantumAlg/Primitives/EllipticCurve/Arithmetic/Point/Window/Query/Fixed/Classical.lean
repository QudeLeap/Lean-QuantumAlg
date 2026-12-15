/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Budget
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Resources.Classical

/-! # The real copied table bits are charged in addition to the original paid reset and rows -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

local notation "ClassicalCount" =>
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (copies : Cells ctx (copyShapes wordWidth)) (copiesDistinct : copies.Distinct)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)

private lemma unlookup_classical_le
    (path : (unlookup (services := services) parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).Path) :
    ClassicalCount ((unlookup parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate).resourcePool path) ≤
      1 + 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * wordWidth + 1) := by
  unfold unlookup at path ⊢
  rw [StoredWordInput.classicalWeight_seq,
    (readout parameters outputDistinct outputSeparate).directReset_classical_weight]
  exact Nat.add_le_add_left
    (FixedUnlookup.restoration_classicalCost_le _ _ _ _ _ _ _ _ _ path.2) 1

/-- The original classical reset/row costs and every structural native table copy are explicit. -/
lemma classicalOperations_le (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (path : (circuit (services := services) parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).Path) :
    ClassicalCount ((circuit parameters bank wholeBank copies copiesDistinct
      parityRoles parityDistinct outputDistinct outputSeparate body).resourcePool path) ≤
      2 * 2 ^ (highRemaining + lowWidth) * wordWidth +
        (1 + 2 ^ (highRemaining + 1) * 2 ^ lowWidth * (2 * wordWidth + 1)) := by
  let target := parameters.frame.cycleTarget parameters.lookup
    parameters.outsideAddress parameters.outsideStack
  let placed := resultTarget parameters bank wholeBank
  have loading := FixedLookup.code_classicalCost_le (oracles := .empty) (services := services)
    parameters.source parameters.lookup target parameters.physical parameters.sameWires placed
    copies copiesDistinct parameters.height path.1
  have finished := unlookup_classical_le parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate path.2.2
  unfold circuit at path ⊢
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    StoredWordInput.pure_classical_weight, Nat.zero_add]
  exact Nat.add_le_add loading finished

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
