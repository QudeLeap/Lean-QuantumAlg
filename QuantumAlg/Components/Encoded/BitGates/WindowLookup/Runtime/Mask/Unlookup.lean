/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.OneHot.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import Lean.Elab.Tactic.Omega

/-! # The measured unlookup's fixed high-selector phase uses its original paid row bits -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services

private def leaf (top : Bool) (label : Fin (2 ^ highRemaining)) :
    Circuit (Model (services := services)) ctx ctx false :=
  FixedPhaseRow.code physical sameWires placement cells distinct measured temporary
    (table top label)
    (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _) lowWidth

/-- Keep the original full high-address order and every paid row computation. -/
def half (top : Bool) : Circuit (Model (services := services)) ctx ctx false :=
  frame.high.circuit physical sameWires
    (leaf frame physical sameWires placement cells distinct measured temporary table top)
    (SelectorTrie.full highRemaining)

private def flipTop : Circuit (Model (services := services)) ctx ctx false :=
  SelectorFrame.placedCircuit physical sameWires
    ((GateSpec.x (frame.high.stack ⟨0, by omega⟩)).program physical .empty)

/-- Retain the original two native top flips and both paid high-address halves. -/
def phase : Circuit (Model (services := services)) ctx ctx false :=
  (flipTop frame physical sameWires).seq
    ((half frame physical sameWires placement cells distinct measured temporary table false).seq
      ((flipTop frame physical sameWires).seq
        (half frame physical sameWires placement cells distinct measured temporary table true)))

/-- Keep the original low native preparation and inverse around the fixed phase. -/
def restoration : Circuit (Model (services := services)) ctx ctx false :=
  (SelectorFrame.placedCircuit physical sameWires (frame.low.program physical .empty)).seq
    ((phase frame physical sameWires placement cells distinct measured temporary table).seq
      (SelectorFrame.placedCircuit physical sameWires (frame.low.uncomputeProgram physical)))

lemma half_quantumTime_le (top : Bool)
    (path : (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).Path) :
    (half frame physical sameWires placement cells distinct measured temporary table top).depth
      Resource.Event.quantumDuration path ≤
        5 * (2 ^ highRemaining - 1) + 2 ^ highRemaining * (2 * lowWidth + 3) := by
  have bound := frame.high.circuitAt_quantumTime_le physical sameWires
    (leaf (services := services) frame physical sameWires placement cells distinct
      measured temporary table top) (2 * lowWidth + 3)
    (fun label selected =>
      FixedPhaseRow.quantumTime_le physical sameWires placement cells distinct measured temporary
        (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
        (frame.highStack_lowWord _) lowWidth selected)
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) path
  exact bound.trans_eq (by rw [SelectorTrie.full_forks, SelectorTrie.full_leaves])

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
