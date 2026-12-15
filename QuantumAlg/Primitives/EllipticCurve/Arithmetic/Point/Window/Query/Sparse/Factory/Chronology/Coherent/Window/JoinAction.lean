/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.End.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ScopedReadout

/-! # A selected paid head, arithmetic column, and native readout act on the same outcome -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma placed_arithmetic_column {Outer Inner : Register}
    (scope : Outer = Inner) (operator : HilbertOperator Inner)
    (source target : Inner.Index) (weight : ℂ)
    (actual : PointColumnAction operator source target weight) :
    PointColumnAction operator source
      (cast (congrArg Register.Index scope) (cast (congrArg Register.Index scope.symm) target))
      weight :=
  (congrArg (fun basis => PointColumnAction operator source basis weight)
    (scope_basis_from_inner scope target)).mpr actual

private def complete_measured_column_of_paid_point
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (scope : (outer.register.prod (S.prod Reference)) =
      ((sparseSeededContext outer capacity high low).register.prod (S.prod Reference))) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let compose := actual_paid_bank_column bank ports scratch digits services environment spec
    Reference state clear
  let measured := actual_paid_window_column bank ports scratch coordinates services environment
    spec Reference state clear
  fun entry outcome readout start native phase =>
    let middle := cast (congrArg Register.Index scope.symm) native
    let attach := compose entry outcome start middle phase
    let finish := measured entry outcome readout start middle phase
    fun fed headColumn pointColumn =>
      let placed := placed_arithmetic_column scope _ fed native phase pointColumn
      finish (attach fed headColumn placed).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
