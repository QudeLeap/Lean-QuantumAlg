/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Time
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Full
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import all QuantumAlg.Core.Execution.Time
import Lean.Elab.Tactic.Omega

/-! # The actual fixed packed lookup retains its native quantum-time bound -/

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

/-- The fixed leaves preserve the original lookup half's quantum-time allowance. -/
lemma half_quantumTime_le (top : Bool)
    (path : (half (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top).Path) :
    (half source frame target physical sameWires placement cells distinct height top).quantumTime
      path ≤ 5 * (2 ^ addressWidth - 1) + 2 ^ addressWidth * (2 * height + 1) := by
  have actual := frame.circuitAt_quantumTime_le physical sameWires (leaf (oracles := oracles)
    (services := services)
      source frame target physical sameWires placement cells distinct height top) (2 * height + 1)
    (fun address inner => MaskControlled.fromRow_quantumTime physical sameWires placement cells
      distinct (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
      (fun bit => Ne.symm (target.outsideStack bit _)) height
      (.vectorGet source (index top address)) inner)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) path
  change (frame.circuitAt physical sameWires
    (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega)).depth
      Resource.Event.quantumDuration path ≤ _
  have complete := SelectorTrie.prune_true addressWidth
  have forks := (congrArg (fun tree : SelectorTrie addressWidth => tree.forks) complete).trans
    (SelectorTrie.full_forks addressWidth)
  have leaves := (congrArg (fun tree : SelectorTrie addressWidth => tree.leaves) complete).trans
    (SelectorTrie.full_leaves addressWidth)
  have counts : ((SelectorTrie.prune addressWidth (fun _ => true)).forks,
      (SelectorTrie.prune addressWidth (fun _ => true)).leaves) =
      (2 ^ addressWidth - 1, 2 ^ addressWidth) :=
    Prod.ext forks leaves
  exact actual.trans_eq
    (congrArg (fun pair : Nat × Nat => 5 * pair.1 + pair.2 * (2 * height + 1)) counts)


private lemma flipTop_time
    (path : (flipTop (oracles := oracles) (services := services) frame physical sameWires).Path) :
    (flipTop frame physical sameWires).quantumTime path = 1 := by
  rcases path
  unfold flipTop SelectorFrame.placedCircuit Circuit.quantumTime
  change DepthExpr.depthEval Resource.Event.quantumDuration
    ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      ((GateSpec.x (frame.stack ⟨0, by omega⟩)).program physical oracles)).eventDepth
        BitWord.model services) = _
  rw [unitaryOfEqualWires_depth]
  rfl

/-- Both halves and their original top gate preserve the previous native quantum schedule. -/
lemma code_quantumTime_le
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height).Path) :
    (code source frame target physical sameWires placement cells distinct height).quantumTime
      path ≤ 2 + 10 * (2 ^ addressWidth - 1) + 2 * 2 ^ addressWidth * (2 * height + 1) := by
  unfold code at path ⊢
  obtain ⟨first, lower, second, upper⟩ := path
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq, Circuit.quantumTime_seq,
    flipTop_time, flipTop_time]
  have lowerTime := half_quantumTime_le
    source frame target physical sameWires placement cells distinct height false lower
  have upperTime := half_quantumTime_le
    source frame target physical sameWires placement cells distinct height true upper
  rw [Nat.mul_assoc]
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
