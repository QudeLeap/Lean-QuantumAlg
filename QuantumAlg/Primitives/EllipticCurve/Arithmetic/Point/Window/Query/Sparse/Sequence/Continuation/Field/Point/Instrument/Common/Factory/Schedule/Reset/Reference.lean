/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset
import all QuantumAlg.Core.Execution.Instrument.Support
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Locality.Reset

/-! # The literal active-bank reset retains mathematical reference support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution

namespace Query.Sparse.Source

/-- Each real MZ outcome and same-cell correction retains every absent reference label. -/
private lemma actual_reset_one_reference_supported
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceSupported (QuditShift.resetCircuit wire output realizations operations services false)
      environment := by
  intro Reference allowed History _ state supported result basis absent
  exact QuantumFourierTransform.Semiclassical.Window.Source.window_sourceReset_reference_support
    wire output realizations environment Reference allowed state supported result basis absent

/-- The real empty word retains the initial restriction and its actual Unit history. -/
private lemma actual_identity_reference_supported
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceSupported (Circuit.id (model := .quantum gates oracles operations services)
      (allowAllocation := false) ctx) environment := by
  intro Reference allowed History _ state supported result basis absent
  have action := (Circuit.execute_id (model := .quantum gates oracles operations services)
    (allowAllocation := false) environment state).trans
      (State.mapHistory_decision _ state
        (fun value : services.HiddenState × History => (value.1, (value.2, ()))))
  apply (congrArg (fun later : State ctx Reference
    (services.HiddenState × (History × Unit)) => (later.block result).matrix basis basis)
      action).trans
  exact classical_reference_support state _ allowed supported result basis absent

/-- Actual forRange composition retains all stage records and the same reference restriction. -/
private lemma actual_forRange_reference_supported
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (count : Nat)
    (body : Fin count → Circuit (.quantum gates oracles operations services) ctx ctx false)
    (supported : ∀ index, ReferenceSupported (body index) environment) :
    ReferenceSupported (Circuit.forRange count body) environment := by
  induction count with
  | zero => exact actual_identity_reference_supported environment
  | succ count inductionHypothesis =>
      exact (supported 0).seq
        (inductionHypothesis (fun index => body index.succ) (fun index => supported index.succ))

/-- The same literal reset constructor preserves virtual future-source zero support internally. -/
private lemma actual_window_reset_reference_supported
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    (ports : QuantumFourierTransform.Semiclassical.Window.Ports ctx totalBits active)
    (output : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) :
    ReferenceSupported (actualWindowResetCode ports output services) environment := by
  apply ReferenceSupported.embed_identity
  apply actual_forRange_reference_supported environment
  intro index
  exact actual_reset_one_reference_supported (ports.wires index)
    (QubitReadouts.outputAt _ (ports.qubits index) output)
    (QuditShift.qubitRealizations _ _ (ports.qubits index) .empty) environment

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
