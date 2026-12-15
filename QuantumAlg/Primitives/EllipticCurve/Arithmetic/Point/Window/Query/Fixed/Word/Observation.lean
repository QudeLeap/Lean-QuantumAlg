/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Restoration.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Operator
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Unlookup.Restoration.Execution
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.OriginalAction

/-! # Recover the literal runtime restoration from the original selector action -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth)))
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

private lemma runtime_row {columns : Nat}
    (parity : Fin columns → CWriteRef ctx .bit)
    (row : Fin columns → CInputRef ctx (.unsignedWord resultWidth))
    (target : Word encoding columns)
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (selector : EncodedBit encoding)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)
    (environment : OracleModel.empty.Interpretation) (store : Store ctx) :
    (RuntimeRow.rowCircuitRecord (oracles := .empty) (services := services) physical sameWires
      measured parity temporary row target distinct selector outside height store).1 =
      FixedPhaseRow.originalRowStore (oracles := .empty) (services := services)
        measured parity temporary row store ∧
    RuntimeRow.actualOperator (services := services) physical sameWires measured parity temporary
      row target distinct selector outside height environment store =
      FixedPhaseRow.originalRowPhase (services := services) physical sameWires measured parity
        temporary row selector target outside distinct height environment store := by
  have saved := RuntimeRow.runtimeRowStore_eq_programRowStore (oracles := .empty)
    (services := services) measured parity temporary row
    (List.ofFn fun index : Fin columns => index) store
  constructor
  · exact (RuntimeRow.rowCircuitRecord_store (oracles := .empty) (services := services)
      physical sameWires measured parity temporary row target distinct selector outside
      height store).trans saved
  · rw [RuntimeRow.actualOperator_eq_maskPhase, saved]
    rfl

private lemma runtime_half (top : Bool) (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) :
    let original := originalHalfAction (services := services) frame physical sameWires cells
      measured temporary table top environment store
    (RuntimeUnlookup.halfRecord (services := services) frame physical sameWires measured
      (workspaceBit cells) temporary (table top) store).1 = original.1 ∧
    RuntimeUnlookup.halfOperator (services := services) frame physical sameWires measured
      (workspaceBit cells) temporary (table top) environment store = original.2 := by
  unfold originalHalfAction RuntimeUnlookup.halfRecord RuntimeUnlookup.halfOperator
  apply SelectorFrame.circuitAt_matches_original
  intro label previous
  exact runtime_row (services := services) physical sameWires measured temporary
    (workspaceBit cells) (table top label) frame.lowWord frame.low.targetDistinct
    (frame.high.stack ⟨highRemaining, by omega⟩) (frame.highStack_lowWord _)
    lowWidth environment previous

/-- The runtime code and the fixed implementation use the same chronological row actions. -/
lemma runtime_restoration_matches_original (environment : OracleModel.empty.Interpretation)
    (store : Store ctx) :
    let original := originalRestorationAction (services := services) frame physical sameWires
      cells measured temporary table environment store
    (RuntimeUnlookup.restorationRecord (services := services) frame physical sameWires measured
      (workspaceBit cells) temporary table store).1 = original.1 ∧
    RuntimeUnlookup.restorationOperator (services := services) frame physical sameWires measured
      (workspaceBit cells) temporary table environment store = original.2 := by
  let first := originalHalfAction (services := services) frame physical sameWires cells
    measured temporary table false environment store
  have lower := runtime_half (services := services) frame physical sameWires cells measured
    temporary table false environment store
  have upper := runtime_half (services := services) frame physical sameWires cells measured
    temporary table true environment first.1
  dsimp only [RuntimeUnlookup.restorationRecord, RuntimeUnlookup.restorationOperator,
    RuntimeUnlookup.phaseRecord, RuntimeUnlookup.phaseOperator, originalRestorationAction]
  rw [lower.1]
  exact ⟨upper.1, by rw [lower.2, upper.2, RuntimeUnlookup.topFlipProgram]⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
