/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Scope.Comparison

/-! # Fixed-query replacement inside the actual runtime window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution ClassicalWorkspace EncodedBit
open ClassicalRoutines.EllipticCurve

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private def RuntimeSameStore {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (first second : Circuit (StoredWordInput.model services) ctx ctx) : Prop :=
  Circuit.SameOutcomes environment (left := first) (right := second) (fun _ => ()) (fun _ => ())

private lemma runtime_scratch_same_store
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (first second : Circuit (StoredWordInput.model services) (runtimeScratchCtx ctx)
      (runtimeScratchCtx ctx))
    (same : RuntimeSameStore environment first second) :
    RuntimeSameStore environment
      (Circuit.workspace (model := StoredWordInput.model services) ctx ctx.canonicalFreshKey
        .bit ctx.canonicalFreshKey_fresh first)
      (Circuit.workspace (model := StoredWordInput.model services) ctx ctx.canonicalFreshKey
        .bit ctx.canonicalFreshKey_fresh second) :=
  Circuit.SameOutcomes.workspace (model := StoredWordInput.model services) (origin := ctx)
    environment ctx.canonicalFreshKey .bit ctx.canonicalFreshKey_fresh
    (left := first) (right := second) (Outcome := Unit) same

private lemma scoped_runtime_window_bank_same_store {ctx : RuntimeCtx .quantum} {w rows : Nat}
    (bank : RuntimeWindowBank ctx w rows) (services : ClassicalOracleModel)
    (row : Fin rows) (stream : Fin 2) (high low : Nat)
    (bounded : high + low ≤ 15) (fits : 2 ^ low ≤ w)
    (environment : (StoredWordInput.model services).Environment) :
    RuntimeSameStore (ctx := ctx) (services := services) environment
      (scopedRuntimeWindowBankCode bank services row stream high low bounded fits)
      (runtimeWindowBankCode bank services row stream high low bounded fits) := by
  unfold scopedRuntimeWindowBankCode runtimeWindowBankCode
  let transported : WindowTables.Outer.Frame (runtimeScratchCtx ctx) w rows :=
    WindowTables.Outer.Frame.transport (kind := .quantum) (ctx := ctx)
      (inner := runtimeScratchCtx ctx) (width := w) (rowCount := rows)
      bank.frame (runtimeScratchTransport ctx)
  have inside := WindowTables.Outer.constructed_runtime_tables_same_store
      (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
      (services := services) (ctx := runtimeScratchCtx ctx) (width := w) (rows := rows)
      (window := high + low + 1) transported row
      (scopedRuntimeWindowTableBody bank services stream high low bounded fits)
      (runtimeWindowTableBody bank services stream high low bounded fits) environment
      (scoped_runtime_window_table_body_same_store (high := high) (low := low)
        bank services stream bounded fits environment)
  exact runtime_scratch_same_store (ctx := ctx) (services := services) environment _ _ inside

private def resetAndReadRuntimeWindow {ctx : RuntimeCtx .quantum} {total active : Nat}
    (services : ClassicalOracleModel) (ports : FourierPorts ctx total active)
    (reset : CWriteRef ctx (.finite 2))
    (paid : Circuit (StoredWordInput.model services) ctx ctx) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let inverse := QuantumFourierTransform.Semiclassical.Window.liftedInverse
    (operations := BitWord.model) (services := services) (allowAllocation := true) ports
  (runtimeResetCode ports reset services).seq (paid.seq inverse)

private lemma reset_and_read_runtime_window_same_store
    {ctx : RuntimeCtx .quantum} {total active : Nat}
    (services : ClassicalOracleModel) (ports : FourierPorts ctx total active)
    (reset : CWriteRef ctx (.finite 2)) (environment : (StoredWordInput.model services).Environment)
    {first second : Circuit (StoredWordInput.model services) ctx ctx}
    (paid : Circuit.SameOutcomes environment (left := first) (right := second)
      (fun _ => ()) (fun _ => ())) :
    Circuit.SameOutcomes environment
      (left := resetAndReadRuntimeWindow services ports reset first)
      (right := resetAndReadRuntimeWindow services ports reset second)
        (fun _ => ()) (fun _ => ()) :=
  Circuit.SameOutcomes.seqStore environment
    (Circuit.SameOutcomes.reflStore environment (runtimeResetCode ports reset services))
    (Circuit.SameOutcomes.seqStore environment paid (Circuit.SameOutcomes.reflStore environment
      (QuantumFourierTransform.Semiclassical.Window.liftedInverse
        (operations := BitWord.model) (services := services) (allowAllocation := true) ports)))

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
