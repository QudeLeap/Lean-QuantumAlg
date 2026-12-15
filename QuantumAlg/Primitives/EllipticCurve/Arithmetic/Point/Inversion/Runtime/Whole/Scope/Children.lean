/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Child
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Normal
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.Reuse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Body
import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Frame.Execution
import all QuantumAlg.Components.Classical.CounterDispatch.Frame.Record
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record

/-!
# Original-matrix contracts for the existing finite Whole children

One deterministic record family is supplied for the already stored children,
before quantifying over the modulus, environment, Reference or input state.
Each record is the actual Whole record rejoined with its unchanged full frame.
Only the child whose existing index equals the original modulus size consumes
the original-matrix theorem. No child Circuit or execution function is created.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

/-- Equality transports the complete deterministic record together with its dependent path. -/
private def transportedRecord {model : ExecutionModel} {localCtx : RuntimeCtx model.kind}
    {allocation : Bool} {first second : Circuit model localCtx localCtx allocation}
    (same : first = second) (actual : Store localCtx → Store localCtx × second.Path) :
    Store localCtx → Store localCtx × first.Path :=
  fun store => same.symm ▸ actual store

/-- Transporting both the circuit and its record preserves the entire execution equality. -/
private lemma executes_transportedRecord
    {model : ExecutionModel} {localCtx : RuntimeCtx model.kind} {allocation : Bool}
    {first second : Circuit model localCtx localCtx allocation} (same : first = second)
    (actualRecord : Store localCtx → Store localCtx × second.Path)
    (expected : UnitaryOperator localCtx.register) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State localCtx Reference (model.HiddenState × History))
    (actual : Circuit.ExecutesUnitaryRecord second actualRecord
      expected environment Reference state) :
    Circuit.ExecutesUnitaryRecord first (transportedRecord same actualRecord)
      expected environment Reference state := by
  cases same
  exact actual

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

variable (role : FoldPlacement.Role) (backwards : Bool)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The existing frame placement of each already fixed child, with its type compiled once. -/
private def originalFramedArms : Fin (w + 2) → Circuit (StoredBits.model services)
    (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w))
    (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) false :=
  fun index => Frame.body (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)
    (arms (services := services) role backwards sameWires refs scratch index)

/-- The actual Whole record at a finite child index, retaining its complete protected frame. -/
private def originalFramedRecordAt (index : Fin (w + 2)) :
    Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) →
      Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) ×
        (originalFramedArms (services := services)
          role backwards sameWires refs scratch index).Path := by
  intro store
  let controlWidth := ClassicalRoutines.CounterDispatch.Scope.controlWidth w
  have intrinsicWithin : index.val ≤ w + 1 := by
    have bound := index.isLt
    omega
  let pieces := (Frame.placement ctx controlWidth).store store
  cases backwards with
  | false =>
      let actual := Whole.forwardRecord (services := services)
        role intrinsicWithin sameWires refs scratch pieces.1
      exact ((Frame.placement ctx controlWidth).store.symm (actual.1, pieces.2), actual.2)
  | true =>
      let actual := Whole.backwardRecord (services := services)
        role intrinsicWithin sameWires refs scratch pieces.1
      exact ((Frame.placement ctx controlWidth).store.symm (actual.1, pieces.2), actual.2)

/-- The same child record transported through the existing list lookup equality. -/
private def originalFramedRecords :
    let framed := originalFramedArms (services := services) role backwards sameWires refs scratch
    (index : Fin (List.ofFn framed).length) →
      Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) →
        Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) ×
          ((List.ofFn framed).get index).Path :=
  let framed := originalFramedArms (services := services) role backwards sameWires refs scratch
  fun index => transportedRecord (List.get_ofFn framed index)
    (originalFramedRecordAt (services := services) role backwards sameWires refs scratch
      (Fin.cast (by simp only [List.length_ofFn]) index))

/-- The unchanged full CQ contract, separate from its deterministic record construction. -/
private def OriginalFramedContract
    (records : (index : Fin (List.ofFn
        (originalFramedArms (services := services) role backwards sameWires refs scratch)).length) →
      Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) →
        Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) ×
          ((List.ofFn (originalFramedArms (services := services)
            role backwards sameWires refs scratch)).get index).Path) : Prop :=
  let controlWidth := ClassicalRoutines.CounterDispatch.Scope.controlWidth w
  let framed := originalFramedArms (services := services) role backwards sameWires refs scratch
  ∀ (value : Fin (2 ^ (w + 1))) (nontrivial : 1 < value.val)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (index : Fin (List.ofFn framed).length), index.val = value.val.size →
    ∀ (state : State (Frame.context ctx controlWidth) Reference (services.HiddenState × History)),
      (∀ entry, 0 < (state.block entry).mass → ∃ before : Store ctx,
        ((Frame.placement ctx controlWidth).store entry.1).1 =
          (Constants.prepareStep (model := StoredBits.model services) refs before true).1 ∧
        (before.read refs.input).toNat = value.val) →
      let original : UnitaryCircuit AlgorithmGate.model OracleModel.empty
          (QubitLayout.canonical
            (ControlledResidentFrame.encoding value.val.size).width).toQuantum :=
        match role with
        | .normal => ControlledResidentNormal.program value.val nontrivial
        | .reuse => ControlledResidentReuse.forward value.val nontrivial
      let within : value.val.size ≤ w + 1 := Nat.size_le.mpr value.isLt
      let forward := (unitaryOfEqualWires
        (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum
      let expected := if backwards then star forward else forward
      Circuit.ExecutesUnitaryRecord ((List.ofFn framed).get index) (records index)
        expected environment Reference state

/-- The actual finite children have uniform full records and the reached original matrix. -/
lemma originalFramedRecords_correct
    (separate : Constants.Separate refs) (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key) :
    OriginalFramedContract (services := services) role backwards sameWires refs scratch
      (originalFramedRecords (services := services) role backwards sameWires refs scratch) := by
  intro value nontrivial environment Reference history finite index reached state supported
  rcases index with ⟨intrinsic, valid⟩
  change intrinsic = value.val.size at reached
  subst intrinsic
  have within : value.val.size ≤ w + 1 := Nat.size_le.mpr value.isLt
  let controlWidth := ClassicalRoutines.CounterDispatch.Scope.controlWidth w
  let original := match role with
    | .normal => ControlledResidentNormal.program value.val nontrivial
    | .reuse => ControlledResidentReuse.forward value.val nontrivial
  let forward : UnitaryOperator ctx.register := (unitaryOfEqualWires
    (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires (bankCore within original)).matrix environment.quantum
  unfold originalFramedRecords
  apply executes_transportedRecord
  cases backwards with
  | false =>
      have actual := framed_forward_execute_original (services := services)
        (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)
        role value.val nontrivial within sameWires refs scratch separate
        scratchInput scratchPlus scratchHalf environment Reference state supported
      exact Frame.executesUnitaryRecord_to_circuit controlWidth
        (Whole.forward (services := services) role within sameWires refs scratch)
        (Whole.forwardRecord (services := services) role within sameWires refs scratch)
        forward environment Reference state actual
  | true =>
      have actual := framed_backward_execute_original (services := services)
        (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)
        role value.val nontrivial within sameWires refs scratch separate
        scratchInput scratchPlus scratchHalf environment Reference state supported
      exact Frame.executesUnitaryRecord_to_circuit controlWidth
        (Whole.backward (services := services) role within sameWires refs scratch)
        (Whole.backwardRecord (services := services) role within sameWires refs scratch)
        (star forward) environment Reference state actual

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
