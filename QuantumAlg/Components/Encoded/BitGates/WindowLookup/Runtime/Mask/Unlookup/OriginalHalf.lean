/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.OriginalReadout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.OriginalAction
import Lean.Elab.Tactic.Omega

/-! # Both actual restoration halves realize the original selector action -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace
open Gate.ClassicalMask (workspaceBit)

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

private def originalHalfAction (top : Bool) (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) : Store ctx × UnitaryOperator ctx.register :=
  let parity := workspaceBit cells
  let rowStore (label : Fin (2 ^ highRemaining)) :=
    FixedPhaseRow.originalRowStore (oracles := .empty) (services := services) measured parity
      temporary (table top label)
  let rowPhase (label : Fin (2 ^ highRemaining)) :=
    FixedPhaseRow.originalRowPhase (services := services) physical sameWires measured parity
      temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) frame.low.targetDistinct lowWidth environment
  frame.high.originalSelectorAction physical sameWires rowStore rowPhase environment
    (SelectorTrie.full highRemaining) 0 (by omega) 0 (by omega) store

/-- The actual half uses the original paid Store and physical operator at every packed input. -/
lemma fixed_half_matches_original (onto : Function.Surjective encoding.encode)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      (physical.toQuantum.wire (frame.lowWord.bit index).wire).identity)
    (top : Bool) (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    let original := originalHalfAction (services := services) frame physical sameWires cells
      measured temporary table top environment store
    (halfRecord (services := services) frame physical sameWires placement cells distinct
      measured temporary table top store).1 = original.1 ∧
    halfOperator (services := services) frame physical sameWires placement cells distinct
      measured temporary table top environment store = original.2 := by
  unfold originalHalfAction halfRecord halfOperator
  apply SelectorFrame.circuitAt_matches_original
  intro label previous
  exact ⟨FixedPhaseRow.fixed_row_store_matches_original (oracles := .empty) (services := services)
      physical sameWires placement cells distinct measured temporary (table top label)
      (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _)
      lowWidth previous,
    FixedPhaseRow.fixed_row_phase_matches_original (services := services) physical sameWires
      placement cells distinct measured temporary (table top label)
      (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord (frame.highStack_lowWord _)
      lowWidth onto matching frame.low.targetDistinct le_rfl environment previous⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
