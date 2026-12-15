/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Size
import Lean.Elab.Tactic.Omega

/-! # The original high selector, phase arms and native unary inverse have exact stored size -/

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

private def storedHalfSize (resultWidth lowWidth highRemaining : Nat) : Nat :=
  19 * (2 ^ highRemaining - 1) +
    2 ^ highRemaining * FixedPhaseRow.storedPhaseRowSize resultWidth (2 ^ lowWidth) lowWidth

private lemma half_size (top : Bool) :
    (half (services := services) frame physical sameWires placement cells distinct
      measured temporary table top).size = storedHalfSize resultWidth lowWidth highRemaining := by
  unfold half SelectorFrame.circuit storedHalfSize
  exact frame.high.circuitAt_full_size physical sameWires _
    (FixedPhaseRow.storedPhaseRowSize resultWidth (2 ^ lowWidth) lowWidth)
    (fun label => FixedPhaseRow.code_size physical sameWires placement cells distinct measured
      temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) lowWidth)
    highRemaining 0 (by omega) 0 (by omega)

private lemma phase_size :
    (phase (services := services) frame physical sameWires placement cells distinct
      measured temporary table).size = 9 + 2 * storedHalfSize resultWidth lowWidth highRemaining
        := by
  unfold phase
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    half_size, half_size]
  let value := storedHalfSize resultWidth lowWidth highRemaining
  change 1 + 3 + (1 + value + (1 + 3 + value)) = 9 + 2 * value
  omega

/-- Both unary programs and all fixed phase arms contribute to the same original restoration. -/
lemma restoration_size :
    (restoration (services := services) frame physical sameWires placement cells distinct
      measured temporary table).size =
      15 + (frame.low.program physical .empty).size +
        2 * storedHalfSize resultWidth lowWidth highRemaining +
        (frame.low.uncomputeProgram physical).size := by
  unfold restoration
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, phase_size,
    SelectorFrame.placed_size, SelectorFrame.placed_size]
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
