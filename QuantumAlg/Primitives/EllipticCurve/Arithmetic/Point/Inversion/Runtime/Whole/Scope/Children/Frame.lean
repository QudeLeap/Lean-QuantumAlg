/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Children
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Record.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Store
import all QuantumAlg.Components.Classical.CounterDispatch.Scope
import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits
import all QuantumAlg.Core.Execution.State

/-!
# Complete structural reads of the fixed actual Whole child records

Both real Whole directions preserve the separated local read. Joining the
unchanged protected frame preserves its lifted counterpart, and transport
through the existing list lookup changes only the dependent path type.
Every finite child is covered, including width zero and unselected children.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution EncodedBit ClassicalRoutines.CounterDispatch

private lemma transportedRecord_store
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allocation : Bool}
    {first second : Circuit model ctx ctx allocation} (same : first = second)
    (actual : Store ctx → Store ctx × second.Path) (store : Store ctx) :
    (transportedRecord same actual store).1 = (actual store).1 := by
  cases same
  rfl

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (backwards : Bool)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private lemma originalFramedRecordAt_read (index : Fin (w + 2))
    (store : Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)))
    {shape : CShape} (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (originalFramedRecordAt (services := services)
      role backwards sameWires refs scratch index store).1.read
        (Frame.liftInput (ClassicalRoutines.CounterDispatch.Scope.controlWidth w) observed) =
      store.read (Frame.liftInput
        (ClassicalRoutines.CounterDispatch.Scope.controlWidth w) observed) := by
  let width := ClassicalRoutines.CounterDispatch.Scope.controlWidth w
  let localStore := ((Frame.placement ctx width).store store).1
  have within : index.val ≤ w + 1 := by have bound := index.isLt; omega
  have before := Frame.placement_store_read width store observed
  cases backwards with
  | false =>
      have joined := Frame.placement_store_replace_read width store
        (Whole.forwardRecord (services := services) role within sameWires refs scratch
          localStore).1 observed
      have actual := whole_forwardRecord_read (services := services)
        role within sameWires refs scratch localStore observed
        halfSeparate plusSeparate scratchSeparate
      exact joined.trans (actual.trans before)
  | true =>
      have joined := Frame.placement_store_replace_read width store
        (Whole.backwardRecord (services := services) role within sameWires refs scratch
          localStore).1 observed
      have actual := whole_backwardRecord_read (services := services)
        role within sameWires refs scratch localStore observed
        halfSeparate plusSeparate scratchSeparate
      exact joined.trans (actual.trans before)

/-- The same fixed child record preserves the full lifted read after its actual returned Store. -/
lemma originalFramedRecords_read
    (index : Fin (List.ofFn (originalFramedArms (services := services)
      role backwards sameWires refs scratch)).length)
    (store : Store (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)))
    {shape : CShape} (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    (originalFramedRecords (services := services)
      role backwards sameWires refs scratch index store).1.read
        (Frame.liftInput (ClassicalRoutines.CounterDispatch.Scope.controlWidth w) observed) =
      store.read (Frame.liftInput
        (ClassicalRoutines.CounterDispatch.Scope.controlWidth w) observed) := by
  let framed := originalFramedArms (services := services) role backwards sameWires refs scratch
  let intrinsic : Fin (w + 2) := Fin.cast (by simp only [List.length_ofFn]) index
  have moved := transportedRecord_store (List.get_ofFn framed index)
    (originalFramedRecordAt (services := services) role backwards sameWires refs scratch intrinsic)
    store
  have actual := originalFramedRecordAt_read (services := services)
    role backwards sameWires refs scratch intrinsic store observed
    halfSeparate plusSeparate scratchSeparate
  exact (congrArg (fun returned : Store
      (Frame.context ctx (ClassicalRoutines.CounterDispatch.Scope.controlWidth w)) =>
    returned.read (Frame.liftInput
      (ClassicalRoutines.CounterDispatch.Scope.controlWidth w) observed)) moved).trans actual

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
