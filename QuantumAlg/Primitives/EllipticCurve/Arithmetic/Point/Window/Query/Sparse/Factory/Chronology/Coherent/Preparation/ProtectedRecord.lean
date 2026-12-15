/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Reset.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.RecordFlow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.TableRead

/-! # The same full paid head record preserves previously retained measurement cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private abbrev ProtectedHeadEntry (outer : RuntimeCtx .quantum)
    (services : ClassicalOracleModel) (History : Type) :=
  Store outer × (services.HiddenState × History)

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity)

private def paid_head_table_feedback_read {shape : CShape} (input : CInputRef outer shape)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ input.storageKeys)
    (afterReset : Store outer) (hiddenState : services.HiddenState) :=
  let outside := headTableShapes capacity high low
  let inside := headFeedbackShapes capacity low
  let table := terminalFrameFrom (Transport.id outer) rfl outside
  let opened : Store table.1 := terminalWorkspaceStore (Transport.id outer) rfl outside afterReset
  let data := bankTableData (highRemaining := high) (lowWidth := low) bank.frame bank.row table.2
  let paid := (data.runtimeRecord (model := Call.Control.model services) spec environment
    (opened, hiddenState)).1.1
  let paidRead := (protected_paid_table_record bank table.2 services environment spec input
    workFree (opened, hiddenState)).down
  let keep := pushed_paid_record_keeps_read outside inside input afterReset paid paidRead
  PLift.up keep

private def prepared_head_record_keeps_read {total : Nat}
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {shape : CShape}
    (input : CInputRef outer shape) (scratchFree : scratch.key ∉ input.storageKeys)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ input.storageKeys)
    (store : Store outer) (hiddenState : services.HiddenState) :=
  let afterReset : Store outer := (chronologicalZeroResetRecord ports scratch services store).1
  let reset := chronological_zero_record_read ports scratch services input scratchFree store
  let ready := (paid_head_table_feedback_read bank services environment spec input workFree
    afterReset hiddenState).down
  let expected := prepared_head_record_store bank services environment spec ports scratch
    store hiddenState
  let read := pushedPaidRecordRead (headTableShapes capacity high low)
    (headFeedbackShapes capacity low) input
  PLift.up (show expected.read read = store.read input from ready.trans reset)

private lemma read_after_kept_store {kind : ProblemKind} {first last : RuntimeCtx kind}
    {shape : CShape} {read : CInputRef last shape} (original : CInputRef first shape)
    {incoming : Store first} {exposed expected : Store last}
    (same : exposed = expected) (kept : expected.read read = incoming.read original) :
    exposed.read read = incoming.read original :=
  (congrArg (fun store : Store last => store.read read) same).trans kept

private def prepared_head_record_read_cast {total : Nat}
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {shape : CShape}
    (input : CInputRef outer shape) (scratchFree : scratch.key ∉ input.storageKeys)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ input.storageKeys)
    (store : Store outer) (hiddenState : services.HiddenState) :=
  let expected := prepared_head_record_store bank services environment spec ports scratch
    store hiddenState
  let kept := (prepared_head_record_keeps_read bank services environment spec ports scratch input
    scratchFree workFree store hiddenState).down
  fun {actual} (defined : actual = expected) =>
    PLift.up (read_after_kept_store input defined kept)

attribute [local irreducible] prepared_head_record_store

private def actual_head_keeps_read {total : Nat} {S Rest : Register}
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2))
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) {shape : CShape}
    (input : CInputRef outer shape) (scratchFree : scratch.key ∉ input.storageKeys)
    (workFree : ∀ key ∈ bank.frame.workKeys, key ∉ input.storageKeys)
    (entry : ProtectedHeadEntry outer services History) :=
  let move := prepared_head_record_read_cast bank services environment spec ports scratch input
    scratchFree workFree entry.1 entry.2.1
  let head := (actual_head_store bank services environment spec ports scratch partition
    Reference state clear entry).down
  move head

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
