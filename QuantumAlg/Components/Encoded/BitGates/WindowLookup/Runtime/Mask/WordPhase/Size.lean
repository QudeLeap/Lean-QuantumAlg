/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Restoration
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Size

/-! # Size of both selector halves, including their paid classical computations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {lowWidth highRemaining : Nat} {outer inner : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (regs : Registers extra inner) (lift : Transport outer inner)
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (wires : physical.toQuantum.wires = inner.quantumLayout.wires)
  (placement : OwnedTarget inner (2 ^ lowWidth))
  (cells : Cells outer (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (temporary : CWriteRef outer .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef outer (.unsignedWord (extra + 3)))

private def storedHalfSize (extra lowWidth highRemaining : Nat) : Nat :=
  19 * (2 ^ highRemaining - 1) +
    2 ^ highRemaining * storedSize extra (2 ^ lowWidth) lowWidth

private lemma half_size (top : Bool) :
    (half (services := services) regs lift frame physical wires placement cells
      distinct temporary table top).size = storedHalfSize extra lowWidth highRemaining := by
  unfold half SelectorFrame.circuit storedHalfSize
  exact frame.high.circuitAt_full_size physical wires _
    (storedSize extra (2 ^ lowWidth) lowWidth)
    (fun label => code_size regs lift physical wires placement cells distinct
      temporary (table top label) (frame.high.stack ⟨highRemaining, by omega⟩) frame.lowWord
      (frame.highStack_lowWord _) lowWidth)
    highRemaining 0 (by omega) 0 (by omega)

private lemma halves_size :
    (halves (services := services) regs lift frame physical wires placement cells
      distinct temporary table).size = 9 + 2 * storedHalfSize extra lowWidth highRemaining
        := by
  unfold halves
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_seq_size,
    half_size, half_size]
  let value := storedHalfSize extra lowWidth highRemaining
  change 1 + 3 + (1 + value + (1 + 3 + value)) = 9 + 2 * value
  omega

/-- The size includes both unary programs and every arm of the two high selectors. -/
lemma restoration_size :
    (restoration (services := services) regs lift frame physical wires placement cells
      distinct temporary table).size =
      15 + (frame.low.program physical .empty).size +
        2 * storedHalfSize extra lowWidth highRemaining +
        (frame.low.uncomputeProgram physical).size := by
  unfold restoration
  rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, halves_size,
    SelectorFrame.placed_size, SelectorFrame.placed_size]
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
