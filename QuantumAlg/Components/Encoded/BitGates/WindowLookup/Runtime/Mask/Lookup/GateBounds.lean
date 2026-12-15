/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.GateCounts
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Scope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import Lean.Elab.Tactic.Omega

/-! # The fixed native lookup preserves all original gate-coordinate ceilings -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace MaskParallel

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

private def halfLimit (addressWidth wordWidth : Nat) (focus : AlgorithmGate.Coordinate) : Nat :=
  (2 ^ addressWidth - 1) * (match focus with
    | .singleQubit => 2
    | .toffoli => 2
    | .cnot => 1) + 2 ^ addressWidth * MaskControlled.controlledGateLimit wordWidth focus false

private def gateLimit (addressWidth wordWidth : Nat) (focus : AlgorithmGate.Coordinate) : Nat :=
  2 * halfLimit addressWidth wordWidth focus +
    if focus = .singleQubit then 2 else 0

private lemma half_gateCost_le (focus : AlgorithmGate.Coordinate) (top : Bool)
    (path : (half (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top).Path) :
    gateCost focus (half source frame target physical sameWires placement cells distinct height
      top) path ≤ halfLimit addressWidth wordWidth focus := by
  have cost := frame.circuitAt_weight_le physical sameWires
    (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    (gateWeight focus) (MaskControlled.controlledGateLimit wordWidth focus false)
    (fun label selected => MaskControlled.fromRow_gateCost_le physical sameWires placement
      cells distinct (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
      (fun bit => Ne.symm (target.outsideStack bit _)) height
      (.vectorGet source (index top label)) focus selected)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path
  exact cost.trans_eq (by
    rw [SelectorTrie.prune_true, SelectorTrie.full_forks, SelectorTrie.full_leaves]
    cases focus <;> rfl)

private lemma flipTop_gateCost (focus : AlgorithmGate.Coordinate)
    (path : (flipTop (oracles := oracles) (services := services) frame physical sameWires).Path) :
    gateCost focus (flipTop frame physical sameWires) path =
      if focus = .singleQubit then 1 else 0 := by
  cases focus <;> rfl

private lemma code_gateCost_le (focus : AlgorithmGate.Coordinate)
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height).Path) :
    gateCost focus (code source frame target physical sameWires placement cells distinct height)
      path ≤ gateLimit addressWidth wordWidth focus := by
  unfold code at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  rw [gateCost_seq, gateCost_seq, gateCost_seq, flipTop_gateCost, flipTop_gateCost]
  dsimp only [Prod.fst, Prod.snd]
  have lowerCost := half_gateCost_le source frame target physical sameWires placement cells distinct
    height focus false lower
  have upperCost := half_gateCost_le source frame target physical sameWires placement cells distinct
    height focus true upper
  unfold gateLimit
  cases focus <;> simp only [reduceCtorEq, ite_true, ite_false] <;> omega

/-- Lexical bit allocation contributes no gate and both halves retain their original ceilings. -/
lemma scopedCode_gateCount_le (focus : AlgorithmGate.Coordinate)
    (path : (scopedCode (oracles := oracles) (services := services) source frame target physical
      sameWires placement height).Path) :
    ResourcePool.count (model := Model (oracles := oracles) (services := services)) (.gate focus)
      ((scopedCode source frame target physical sameWires placement height).resourcePool path) ≤
        gateLimit addressWidth wordWidth focus := by
  rw [← ResourcePool.weightedCount_eq_count_of_indicator (gateWeight focus) (.gate focus)
    (fun event => by cases event <;> simp [gateWeight])]
  exact withCellsWithQuantumWiresFrom_weightedCount_le
    (model := Model (oracles := oracles) (services := services))
    (transport := Transport.id ctx) (same := rfl) (shapes :=
      Gate.ClassicalMask.copyShapes wordWidth)
    (body := scopedBody source frame target physical sameWires placement height)
    (gateWeight focus) _
    (fun innerCells separated transport _ same extension selected =>
      code_gateCost_le (transport.liftInput source) frame target physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placement.underPrefix extension) innerCells separated height focus selected)
    path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
