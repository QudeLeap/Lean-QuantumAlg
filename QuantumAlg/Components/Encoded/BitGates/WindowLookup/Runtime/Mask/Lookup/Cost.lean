/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Scope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import Lean.Elab.Tactic.Omega

/-! # Charge all actual packed row copies without mixing classical and quantum resources -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat)

private lemma half_cost_le (top : Bool)
    (path : (half (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top).Path) :
    classicalCost (half source frame target physical sameWires placement cells distinct height
      top) path ≤ 2 ^ addressWidth * wordWidth := by
  have cost := frame.circuitAt_weight_le physical sameWires
    (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    Resource.Event.classicalOperationWeight wordWidth
    (fun label selected => (MaskControlled.fromRow_classicalCost physical sameWires placement
      cells distinct (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
      (fun bit => Ne.symm (target.outsideStack bit _)) height
      (.vectorGet source (index top label)) selected).le)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path
  exact cost.trans_eq (by
    rw [SelectorTrie.prune_true, SelectorTrie.full_forks, SelectorTrie.full_leaves]
    simp only [SelectorFrame.hybridForkWeight, Resource.Event.classicalOperationWeight,
      Nat.mul_zero, Nat.add_zero, Nat.zero_add])

private lemma flipTop_cost
    (path : (flipTop (oracles := oracles) (services := services) frame physical sameWires).Path) :
    classicalCost (flipTop frame physical sameWires) path = 0 := by
  exact pureClassicalCost (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    ((GateSpec.x (frame.stack ⟨0, by omega⟩)).program physical oracles)) path

/-- The whole fixed table pays the actual native copies from every original address. -/
lemma code_classicalCost_le
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height).Path) :
    classicalCost (code source frame target physical sameWires placement cells distinct height)
      path ≤ 2 * 2 ^ addressWidth * wordWidth := by
  unfold code at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  rw [classicalCost_seq, classicalCost_seq, classicalCost_seq, flipTop_cost, flipTop_cost]
  dsimp only [Prod.fst, Prod.snd]
  have lowerCost := half_cost_le source frame target physical sameWires placement cells distinct
    height false lower
  have upperCost := half_cost_le source frame target physical sameWires placement cells distinct
    height true upper
  rw [Nat.mul_assoc]
  omega

/-- The reused lexical bank does not add native events beyond the charged word copies. -/
lemma scopedCode_classicalCost_le
    (path : (scopedCode (oracles := oracles) (services := services) source frame target physical
      sameWires placement height).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((scopedCode source frame target physical sameWires placement height).resourcePool path) ≤
        2 * 2 ^ addressWidth * wordWidth :=
  withCellsWithQuantumWiresFrom_weightedCount_le
    (model := Model (oracles := oracles) (services := services))
    (transport := Transport.id ctx) (same := rfl) (shapes :=
      Gate.ClassicalMask.copyShapes wordWidth)
    (body := scopedBody source frame target physical sameWires placement height)
    Resource.Event.classicalOperationWeight _
    (fun innerCells separated transport _ same extension selected =>
      code_classicalCost_le (transport.liftInput source) frame target physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placement.underPrefix extension) innerCells separated height selected)
    path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
