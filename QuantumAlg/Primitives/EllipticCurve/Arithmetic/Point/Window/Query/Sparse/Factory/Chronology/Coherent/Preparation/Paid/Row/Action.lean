/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.AtHead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Store

/-! # The actual quantum head returns the Store holding its selected paid row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def feed_row_store_proof {Store : Type} {actual prepared : Store}
    {InputReady RowValid : Prop}
    (align : actual = prepared → InputReady → PLift RowValid)
    (head : PLift (actual = prepared)) : InputReady → PLift RowValid :=
  align head.down

private abbrev PaidHeadInputRecord (outer : RuntimeCtx .quantum)
    (services : ClassicalOracleModel) (History : Type) :=
  Prod (Store outer) (Prod services.HiddenState History)

private abbrev LivePaidHeadZero {outer : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports outer total active) {R : Register} {H : Type} [Fintype H]
    (state : State outer R H) :=
  ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state

private structure PaidHeadRowSelection {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (scratch : CWriteRef outer (.finite 2)) (witness : Input.Witness capacity scalarWidth) where
  large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth
  second : Bool
  index : Fin (baseCount + 1)
  offset : CInputRef outer (PointEquality.RawPointShape capacity)
  scratchFree : scratch.key ∉ (divisionInputs bank.frame offset bank.row).storageKeys

private def paid_head_row_at_entry {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (witness : Input.Witness capacity scalarWidth)
    (selection : PaidHeadRowSelection (baseCount := baseCount) bank scratch witness)
    {History : Type} (entry : PaidHeadInputRecord outer services History) :=
  @paid_row_same_record params capacity rowCount high low total scalarWidth baseCount outer
    bank ports scratch services environment witness selection.large selection.second
    selection.index selection.offset selection.scratchFree entry.1 entry.2.1

private def actual_head_paid_row_value {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth baseCount : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S Rest : Register}
    (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (witness : Input.Witness capacity scalarWidth)
    (selection : PaidHeadRowSelection (baseCount := baseCount) bank scratch witness)
    (Reference : Register) {History : Type} [historyFinite : Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : LivePaidHeadZero ports state) :=
  let spec : ModulusSpec capacity := witness.curve.field
  let observed := @actual_head_store params capacity rowCount high low outer bank services
    environment spec total S Rest ports scratch partition Reference History historyFinite state
    clear
  let move := paid_head_row_at_entry bank ports scratch services environment witness selection
    (History := History)
  fun entry => feed_row_store_proof (move entry) (observed entry)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
