/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # The measured parity phase follows the real chronological row Store -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private lemma execute_classical_then_unitary
    (first second : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false)
    (firstRecord : Store ctx → Store ctx × first.Path)
    (secondRecord : Store ctx → Store ctx × second.Path)
    (selected : Store ctx → UnitaryOperator ctx.register)
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (firstLaw : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      first.execute environment Reference state =
        state.mapClassical (fun entry =>
          let saved := firstRecord entry.1
          (saved.1, (entry.2.1, (entry.2.2, saved.2)))))
    (secondLaw : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      Circuit.ExecutesStoreUnitaryRecord second secondRecord selected environment Reference state)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (first.seq second)
      (Circuit.sequenceStoreRecord first second firstRecord secondRecord)
      (fun store => selected (firstRecord store).1) environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord at secondLaw ⊢
  rw [Circuit.execute_seq, firstLaw, secondLaw, ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {wordWidth columns : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx columns)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes columns)) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits wordWidth)) (temporary : CWriteRef ctx .bit)
  (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
  (selector : EncodedBit encoding) (target : Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

private def phase : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskControlled.controlled physical sameWires placement cells distinct selector target.bit
    outside height true

private def computedRecord (store : Store ctx) :
    Store ctx × (compute (oracles := oracles) (services := services)
      cells measured temporary table).Path :=
  RuntimeRow.rowRecord measured (Gate.ClassicalMask.workspaceBit cells) temporary table
    (List.ofFn id) store

/-- The real phase child reads the same row parity writes previously consumed from the packed
word. -/
def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services) physical sameWires placement cells
      distinct measured temporary table selector target outside height).Path :=
  Circuit.sequenceStoreRecord (compute cells measured temporary table)
    (phase physical sameWires placement cells distinct selector target outside height)
    (computedRecord cells measured temporary table)
    (MaskControlled.record physical sameWires placement cells distinct selector target.bit
      outside height true) store

/-- The operator uses the actual row Store after the original classical computation. -/
def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskControlled.operator (services := services)
    physical sameWires placement cells distinct selector target.bit outside height true environment
    (computedRecord (oracles := oracles) (services := services) cells measured temporary table
      store).1

/-- The fixed phase retains every paid classical path and the complete external Reference. -/
lemma execute_record
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code physical sameWires placement cells distinct measured temporary table selector target
        outside height)
      (record physical sameWires placement cells distinct measured temporary table selector target
        outside height)
      (operator (services := services) physical sameWires placement cells distinct measured
        temporary table selector target outside height environment.quantum)
      environment Reference state :=
  execute_classical_then_unitary (compute cells measured temporary table)
    (phase physical sameWires placement cells distinct selector target outside height)
    (computedRecord cells measured temporary table)
    (MaskControlled.record physical sameWires placement cells distinct selector target.bit
      outside height true)
    (MaskControlled.operator (services := services)
      physical sameWires placement cells distinct selector target.bit outside height true
      environment.quantum) environment
    (RuntimeRow.rowProgram_execute measured (Gate.ClassicalMask.workspaceBit cells)
      temporary table (List.ofFn id) environment)
    (MaskControlled.execute_record physical sameWires placement cells distinct selector target.bit
      outside height true environment) Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
