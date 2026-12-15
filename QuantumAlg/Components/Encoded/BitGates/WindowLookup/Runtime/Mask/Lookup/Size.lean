/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Pass.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Selector.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Scope
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size
import Lean.Elab.Tactic.Omega

/-! # Count every fixed lookup arm and the one actual lexical copy bank -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

namespace MaskControlled

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

private def controlledStoredSize (width height : Nat) (phase : Bool) : Nat :=
  4 + width * (if phase then 8 else 4) + 2 * allocatedStoredSize width height phase

lemma controlled_size (phase : Bool) :
    (controlled (oracles := oracles) (services := services) physical sameWires placement
      cells distinct selector target outside height phase).size =
      controlledStoredSize width height phase := by
  unfold controlled controlledStoredSize
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, allocatedPass_size, allocatedPass_size,
    MaskPivot.code_size]
  omega

private def storedRowSize (width height : Nat) : Nat :=
  2 * width + 2 + controlledStoredSize width height false

lemma fromRow_size (source : CInputRef ctx (.unsignedWord width)) :
    (fromRow (oracles := oracles) (services := services) physical sameWires placement cells
      distinct selector target outside height source).size = storedRowSize width height := by
  unfold fromRow storedRowSize
  rw [Circuit.circuit_seq_size, MaskLoad.code_size, controlled_size]
  omega

end MaskControlled

namespace FixedLookup

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat)

private def halfStoredSize (addressWidth wordWidth height : Nat) : Nat :=
  19 * (2 ^ addressWidth - 1) + 2 ^ addressWidth * MaskControlled.storedRowSize wordWidth height

private lemma half_size (top : Bool) :
    (half (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height top).size =
        halfStoredSize addressWidth wordWidth height := by
  unfold half SelectorFrame.circuit halfStoredSize
  rw [SelectorTrie.prune_true]
  exact frame.circuitAt_full_size physical sameWires _
    (MaskControlled.storedRowSize wordWidth height)
    (fun index => MaskControlled.fromRow_size physical sameWires placement cells distinct
      (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
      (fun bit => Ne.symm (target.outsideStack bit _)) height
      (.vectorGet source (RuntimeTable.index top index))) addressWidth 0 (by omega) 0 (by omega)

private lemma code_size :
    (code (oracles := oracles) (services := services) source frame target physical sameWires
      placement cells distinct height).size = 9 + 2 * halfStoredSize addressWidth wordWidth height
        := by
  unfold code
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    half_size, half_size]
  change 1 + 3 + (1 + halfStoredSize addressWidth wordWidth height +
    (1 + 3 + halfStoredSize addressWidth wordWidth height)) =
      9 + 2 * halfStoredSize addressWidth wordWidth height
  omega

/-- Static size charges every selector arm, both traversals, and the actual lexical bank. -/
lemma scopedCode_size :
    (scopedCode (oracles := oracles) (services := services) source frame target physical
      sameWires placement height).size =
        wordWidth + (10 + 2 * halfStoredSize addressWidth wordWidth height) := by
  unfold scopedCode withCellsWithQuantumWires
  have actual := withCellsWithQuantumWiresFrom_size
    (model := Model (oracles := oracles) (services := services))
    (Transport.id ctx) rfl (Gate.ClassicalMask.copyShapes wordWidth)
    (10 + 2 * halfStoredSize addressWidth wordWidth height)
    (scopedBody source frame target physical sameWires placement height)
    (by
      intro inner actualCells actualDistinct transport separated same extension
      unfold scopedBody
      rw [Circuit.circuit_embed_size, code_size]
      omega)
  simpa only [Gate.ClassicalMask.copyShapes, List.length_ofFn] using actual

end FixedLookup

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
