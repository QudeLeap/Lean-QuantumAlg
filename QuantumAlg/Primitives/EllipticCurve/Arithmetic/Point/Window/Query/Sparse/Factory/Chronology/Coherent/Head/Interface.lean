/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.SourceInput

/-! # A complete measured source head uses one path type for both interpretations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure SourceHead (ctx : RuntimeCtx .quantum) (Reference : Register)
    (services : ClassicalOracleModel) where
  code : Circuit (Call.Control.model services) ctx ctx true
  before : UnitaryOperator Reference
  after : UnitaryOperator Reference
  fed : (History : Type) → [Fintype History] →
    State ctx Reference (services.HiddenState × History) →
    State ctx Reference (services.HiddenState × (History × code.Path))

private def SourceHead.Agrees {ctx : RuntimeCtx .quantum} {Reference : Register}
    {services : ClassicalOracleModel} (head : SourceHead ctx Reference services)
    (environment : (Call.Control.model services).Environment) {History : Type} [Fintype History]
    (input : State ctx Reference (services.HiddenState × History)) : Prop :=
  head.fed History (input.applyUnitary (fun _ => referenceAction head.before)) =
    (head.code.execute environment Reference input).applyUnitary
      (fun _ => referenceAction head.after)

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low totalBits
    before later : Nat}
  {outer : RuntimeCtx .quantum} (bank : BankScopeProgramData params capacity rowCount high low
    outer)
  (ports : Ports outer totalBits (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private def rawFedSourceHead : SourceHead outer (S.prod Reference) services where
  code := (actualWindowResetCode ports scratch services).seq
    ((bank.commonCode services).seq (sparseInverseCode ports services))
  before := beforeSourceOperator (S := S) (high := high) (low := low)
    (before := before) (later := later) coordinates Reference
  after := sparseSavedSourceOperator (S := S) (high := high) (low := low)
    (before := before) (later := later) coordinates Reference
  fed := fun _ _ input =>
    sparseRawFedMeasured (S := S) bank ports scratch coordinates services environment Reference
      input

private lemma raw_fed_source_head_agrees
    (wires : ∀ bit, ports.wires bit = commonWindowWire bank bit)
    {History : Type} [Fintype History]
    (input : State outer (S.prod Reference) (services.HiddenState × History))
    (zero : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low) (later := later) coordinates input) :
    (rawFedSourceHead bank ports scratch coordinates services environment Reference).Agrees
      environment input :=
  sparse_raw_fed_step_law (S := S) (before := before) (later := later)
    bank ports scratch wires coordinates services environment Reference input zero

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
