/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Comparison

/-! # Fixed queries in the actual paid table and scratch scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve

private def scopedRuntimeWindowTableBody {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (stream : Fin 2) (high low : Nat) (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    {inner : RuntimeCtx .quantum}
    (lift : Transport (runtimeScratchCtx ctx) inner)
    (same : (runtimeScratchCtx ctx).quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix (runtimeScratchCtx ctx) inner)
    (table : WindowTables.TableFrame inner w (2 ^ (high + low + 1))) :
    Circuit (StoredWordInput.model services) inner inner true :=
  let inside : RuntimeWindowBank inner w rows :=
    @runtimeWindowTableBank ctx inner w rows bank lift same extension
  let ports : DivisionPorts inner w :=
    @RuntimeWindowBank.divisionPorts inner w rows inside stream high low bounded fits table
  let owned : OwnedBank inner := @RuntimeWindowBank.bank inner w rows inside
  let scratch : CWriteRef inner .bit := @runtimeTableScratch ctx inner lift
  @scopedRuntimeSixFeedback inner w services ports owned
    (@RuntimeWindowBank.sameBank inner w rows inside) scratch

/-- Build and remove the same five paid tables around the actual six-query bank body. -/
private def scopedRuntimeWindowBankCode {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (row : Fin rows) (stream : Fin 2) (high low : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let lift := runtimeScratchTransport ctx
  Circuit.workspace (model := StoredWordInput.model services) ctx
    ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh
    ((bank.frame.transport lift).withConstructedRuntimeQuantumTables row
      (scopedRuntimeWindowTableBody bank services stream high low bounded fits))

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def RuntimeTableBodyEquivalent {ctx : RuntimeCtx .quantum} {w window : Nat}
    {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (first second : WindowTables.Outer.RuntimeTableContinuation (StoredWordInput.model services)
      (runtimeScratchCtx ctx) w window) : Prop :=
  ∀ {inner : RuntimeCtx .quantum} (lift : Transport (runtimeScratchCtx ctx) inner)
    (wires : (runtimeScratchCtx ctx).quantumLayout.wires = inner.quantumLayout.wires)
    (extension : WorkspacePrefix (runtimeScratchCtx ctx) inner)
    (table : WindowTables.TableFrame inner w (2 ^ window)),
    Circuit.SameOutcomes environment
      (left := first lift wires extension table)
      (right := second lift wires extension table) (fun _ => ()) (fun _ => ())

private lemma scoped_runtime_window_table_body_same_store
    {ctx : RuntimeCtx .quantum} {w rows high low : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel) (stream : Fin 2)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    (environment : (StoredWordInput.model services).Environment) :
    RuntimeTableBodyEquivalent (ctx := ctx) (w := w) (window := high + low + 1)
      (services := services) environment
      (scopedRuntimeWindowTableBody bank services stream high low bounded fits)
      (runtimeWindowTableBody bank services stream high low bounded fits) := by
  intro inner lift wires extension table
  unfold scopedRuntimeWindowTableBody runtimeWindowTableBody RuntimeWindowBank.feedbackCode
  let inside := @runtimeWindowTableBank ctx inner w rows bank lift wires extension
  let ports := inside.divisionPorts stream high low bounded fits table
  let scratch := @runtimeTableScratch ctx inner lift
  exact scoped_runtime_six_feedback_same_store services ports inside.bank inside.sameBank
    scratch environment

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
