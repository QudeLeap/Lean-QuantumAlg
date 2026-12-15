/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Time
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program

/-! # The fixed physical phase reads the same already separated paid parity outputs -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {wordWidth columns : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx columns)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes columns)) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits wordWidth)) (temporary : CWriteRef ctx .bit)
  (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
  (selector : EncodedBit encoding) (target : Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def compute : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  RuntimeRow.rowProgram measured (Gate.ClassicalMask.workspaceBit cells) temporary table
    (List.ofFn (fun index : Fin columns => index))

/-- Use the original paid XOR rows and a fixed transpose pass with the original control qubit. -/
def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (compute cells measured temporary table).seq
    (MaskControlled.controlled physical sameWires placement cells distinct selector target.bit
      outside height true)

/-- The actual parity computation costs no quantum time and every phase keeps the old bound. -/
lemma quantumTime_le
    (path : (code (oracles := oracles) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).Path) :
    (code physical sameWires placement cells distinct measured temporary table selector target
      outside height).quantumTime path ≤ 2 * height + 3 := by
  unfold code at path ⊢
  obtain ⟨computed, correction⟩ := path
  rw [Circuit.quantumTime_seq]
  have classical :
      (compute (oracles := oracles) (services := services) cells measured temporary
        table).quantumTime
        computed = 0 :=
    RuntimeRow.rowProgram_quantumTime measured (Gate.ClassicalMask.workspaceBit cells)
      temporary table (List.ofFn (fun index : Fin columns => index)) computed
  rw [classical, zero_add]
  exact MaskControlled.controlled_quantumTime physical sameWires placement cells distinct
    selector target.bit outside height true correction

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
