/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.PhaseRow.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.OriginalOperator
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Row.Program
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word

/-! # Compare the paid row with the original physical Store and mask phase -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow

open Execution Execution.ClassicalWorkspace MaskParallel
open Gate.ClassicalMask (workspaceBit)

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {wordWidth columns : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def originalParityWord (parity : Fin columns → CWriteRef ctx .bit)
    (store : Store ctx) : Fin (2 ^ columns) :=
  ⟨Nat.ofBits (fun index => (store.read (.storage (parity index).toCStorageRef)).toBool),
    Nat.ofBits_lt_two_pow _⟩

private def originalRowStore (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (store : Store ctx) : Store ctx :=
  (RuntimeRow.rowRecord (oracles := oracles) (services := services) measured parity temporary
    table (List.ofFn id) store).1

private def originalRowPhase (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (measured : CInputRef ctx (.bits wordWidth))
    (parity : Fin columns → CWriteRef ctx .bit) (temporary : CWriteRef ctx .bit)
    (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
    (selector : EncodedBit encoding) (target : Word encoding columns)
    (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
    (unique : Function.Injective (fun index => (target.bit index).wire)) (height : Nat)
    (environment : oracles.Interpretation) (store : Store ctx) : UnitaryOperator ctx.register :=
  let saved := originalRowStore (oracles := oracles) (services := services) measured parity
    temporary table store
  (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordMaskParityPhaseProgram physical oracles target unique selector outside
      (originalParityWord parity saved) height)).matrix environment

variable (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx columns)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes columns)) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits wordWidth)) (temporary : CWriteRef ctx .bit)
  (table : Fin columns → CInputRef ctx (.unsignedWord wordWidth))
  (selector : EncodedBit encoding) (target : Word encoding columns)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire) (height : Nat)

/-- The actual phase row leaves all Store writes to the original paid parity computation. -/
lemma fixed_row_store_matches_original (store : Store ctx) :
    (record (oracles := oracles) (services := services) physical sameWires placement cells distinct
      measured temporary table selector target outside height store).1 =
    originalRowStore (oracles := oracles) (services := services) measured (workspaceBit cells)
      temporary table store := by
  let after := originalRowStore (oracles := oracles) (services := services) measured
    (workspaceBit cells) temporary table store
  change (MaskControlled.centerRecord (oracles := oracles) (services := services) physical sameWires
    cells selector target.bit outside true after).1 = after
  exact MaskControlled.center_keeps_store (oracles := oracles) (services := services) cells target
    after physical sameWires selector outside true

/-- The original unitary reads the bits from those same parity writes on the same physical wires. -/
lemma fixed_row_phase_matches_original (onto : Function.Surjective encoding.encode)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      (physical.toQuantum.wire (target.bit index).wire).identity)
    (unique : Function.Injective (fun index => (target.bit index).wire))
    (covered : columns ≤ 2 ^ height) (environment : oracles.Interpretation) (store : Store ctx) :
    operator (services := services) physical sameWires placement cells distinct measured temporary
      table selector target outside height environment store =
    originalRowPhase (services := services) physical sameWires measured (workspaceBit cells)
      temporary table selector target outside unique height environment store := by
  let after := originalRowStore (oracles := oracles) (services := services) measured
    (workspaceBit cells) temporary table store
  exact MaskControlled.operator_eq_originalWord onto physical sameWires placement cells distinct
    selector target outside matching unique height covered environment after true

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedPhaseRow
