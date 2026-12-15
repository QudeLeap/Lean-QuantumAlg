/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.State
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Base
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head.Interface

/-! # The exact recorded window at the generic bank and literal code boundaries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.Modular Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def certified_raw_fed_window {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let measured := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let actual := (raw_fed_window_matrix_output bank ports scratch services environment spec
    Reference state clear coordinates).down
  certify_kernel_output measured actual

private def retype_aligned_window {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {first second : Circuit model ctx ctx true} (same : first = second)
    {Original Outcome History : Type} [Fintype Original] [Fintype Outcome] [Fintype History]
    {Reference : Register} {state : ExecutionState Original (ctx.register.prod Reference)}
    {finish : State ctx Reference (model.HiddenState × (History × first.Path))}
    (actual : AlignedMeasuredColumn (Outcome := Outcome) state finish) :
    AlignedMeasuredColumn (Outcome := Outcome) state
      (cast (congrArg (fun code => State ctx Reference (model.HiddenState ×
        (History × code.Path))) same) finish) := by
  cases same
  exact actual

private def certified_raw_fed_source_window {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let head := rawFedSourceHead bank ports scratch coordinates services environment Reference
  let measured := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let actual := (raw_fed_window_matrix_output bank ports scratch services environment spec
    Reference state clear coordinates).down
  certify_kernel_output (finish := head.fed History state) measured actual

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
