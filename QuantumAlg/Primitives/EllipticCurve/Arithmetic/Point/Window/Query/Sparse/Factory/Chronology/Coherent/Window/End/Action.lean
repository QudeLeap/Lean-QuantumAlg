/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.InverseColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome

/-! # The actual bank column carries its arithmetic scalar through the measured inverse -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def append_actual_inverse_column
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (Reference : Register) (store : Store ctx) (measured : Bits active)
    (point actual : HilbertOperator (ctx.register.prod Reference))
    (operator : actual = sourceWindowKraus ports Reference store measured * point)
    (initial middle : (ctx.register.prod Reference).Index) (phase : ℂ) :=
  let selected := (bankCoordinates ports.wires ports.qubits middle.1).1
  let scalar := measuredWindowScalar ports store measured selected
  let terminal := clearMeasuredDigit ports Reference middle
  let inverse := sourceWindowKraus ports Reference store measured
  let next := measured_inverse_column ports Reference store measured middle
  let columns := point_column_compose point inverse initial middle terminal phase scalar
  fun (first : PointColumnAction point initial middle phase) =>
    let action : PointColumnAction _ initial terminal (phase * scalar) := columns first next
    PLift.up ((congrArg (fun child => PointColumnAction child initial terminal (phase * scalar))
      operator).mpr action)

private def actual_paid_window_column
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let Ref := S.prod Reference
  let point := actual_raw_fed_bank_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let actual := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  fun entry outcome measured initial middle phase =>
    let store := (point.record entry outcome).1
    let column := point.operator entry outcome
    let original := actual.operator entry (outcome, measured)
    append_actual_inverse_column ports Ref store measured column original rfl initial middle phase

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
