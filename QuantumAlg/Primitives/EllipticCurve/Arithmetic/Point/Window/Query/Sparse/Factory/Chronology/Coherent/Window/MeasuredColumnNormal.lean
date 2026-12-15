/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Native.Measured

/-! # The original numerical column in the native measured window register -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_measured_window_blocks raw_fed_bank_partition_blocks
  PointColumnAction

private structure MeasuredActionProof (R : Register) where
  operator : HilbertOperator R
  start : R.Index
  stop : R.Index
  coefficient : ℂ
  law : PointColumnAction operator start stop coefficient

private def measured_action_proof
    {R : Register} {operator : HilbertOperator R} {start stop : R.Index} {coefficient : ℂ}
    (verified : PointColumnAction operator start stop coefficient) :
    MeasuredActionProof R :=
  @MeasuredActionProof.mk R operator start stop coefficient verified

private def verified_affine_native_columns
    {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) (scratch : CWriteRef outer (.finite 2))
    {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :=
  let proof := paid_measured_original_column_at bank ports scratch coordinates services
    environment Reference state clear data reference
  fun entry mask bits valid =>
    let verified := (proof entry mask bits valid).down
    @measured_action_proof (outer.register.prod (S.prod Reference)) _ _ _ _ verified

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
