/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Size
import Lean.Elab.Tactic.Omega

/-! # Every native parity operation and stored phase arm is included in static size -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private lemma parityFold_size (parity temporary : CWriteRef ctx .bit)
    (pairs : List (CInputRef ctx .bit × CInputRef ctx .bit)) :
    (RuntimeParity.foldProgram (oracles := oracles) (services := services)
      parity temporary pairs).size = 1 + pairs.length * 4 := by
  induction pairs with
  | nil => rfl
  | cons first rest ih =>
      change 1 + 3 + (RuntimeParity.foldProgram (oracles := oracles) (services := services)
        parity temporary rest).size = _
      rw [ih, List.length_cons]
      omega

private lemma rowProgram_size {wordWidth columns : Nat}
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (indices : List (Fin columns)) :
    (RuntimeRow.rowProgram (oracles := oracles) (services := services)
      measured parity temporary table indices).size = 1 + indices.length * (4 + wordWidth * 4) := by
  induction indices with
  | nil => simp only [RuntimeRow.rowProgram, Circuit.circuit_id_size, List.length_nil, zero_mul,
    add_zero]
  | cons first rest ih =>
      unfold RuntimeRow.rowProgram RuntimeParity.program
      rw [Circuit.circuit_seq_size, Circuit.circuit_seq_size, parityFold_size,
        RuntimeParity.inputs, List.length_ofFn]
      erw [ih]
      change 1 + (1 + 1 + (1 + wordWidth * 4)) + (1 + rest.length * (4 + wordWidth * 4)) = _
      rw [List.length_cons, Nat.add_mul]
      omega

private def storedPhaseRowSize (wordWidth columns height : Nat) : Nat :=
  2 + columns * (4 + wordWidth * 4) + MaskControlled.controlledStoredSize columns height true

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {wordWidth columns : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx columns)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes columns)) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits wordWidth)) (temporary : CWriteRef ctx .bit)
  (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
  (selector : EncodedBit encoding) (target : EncodedBit.Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

/-- The original paid row and all native fixed phase arms determine the static size exactly. -/
lemma code_size :
    (code (oracles := oracles) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).size =
        storedPhaseRowSize wordWidth columns height := by
  unfold code compute storedPhaseRowSize
  rw [Circuit.circuit_seq_size, rowProgram_size, MaskControlled.controlled_size, List.length_ofFn]
  omega

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
