/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.PushRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.TableRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ZeroRecord

/-! # The actual supported reset and paid table preserve every pre-Seed matrix entry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource
open ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Sequence QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def add_feedback_to_head
    {Original Current : Type} [Fintype Original] [Fintype Current]
    {source : Register} {table : RuntimeCtx .quantum}
    (services : ClassicalOracleModel) (capacity low : Nat) (Reference : Register)
    {initial : ExecutionState Original source} {paid : State table Reference Current}
    {same : source = table.register.prod Reference}
    {record : Original → Store table × Current} {decision : DecidableEq (Store table × Current)}
    (prior : paid = @ExecutionState.mapClassical Original (Store table × Current) _ _
      (table.register.prod Reference) decision (castScopeRegister same initial) record) :=
  let feedback := terminal_workspace_record_map (model := Call.Control.model services)
    (Transport.id table) rfl Reference (Sampling.Storage.shapes (.shared capacity) (2 ^ low))
    paid
  scope_moves_from_laws prior feedback

private def reset_workspace_head_record
    {outer : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : Ports outer totalBits active) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (shapes : List CShape) :=
  let reset := actualWindowResetCode ports scratch services
  let current := reset.execute environment Reference state
  let zero := chronological_zero_reset_execute ports scratch services environment Reference
    state clear
  let resetLaw := scope_mapClassical_without_cast state _ zero
  let workspace := terminal_workspace_record_map (model := Call.Control.model services)
    (Transport.id outer) rfl Reference shapes current
  scope_moves_from_laws resetLaw workspace

private def supported_paid_head_record {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (high + low + 1)) (scratch : CWriteRef outer (.finite 2))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let reset := actualWindowResetCode ports scratch services
  let current := reset.execute environment Reference state
  let first := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let ready := (reset_workspace_head_record ports scratch services environment Reference
    state clear first).down
  let actualPaid := (paid_chronological_table_record bank services environment spec
    Reference current).down
  let payment := scope_mapClassical_without_cast _ _ actualPaid
  let afterPayment := (scope_moves_from_laws ready payment).down
  add_feedback_to_head services capacity low Reference afterPayment

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
