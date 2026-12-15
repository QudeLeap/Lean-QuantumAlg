/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.First
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Prepared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Reset

/-! # The paid first-window support passes through its actual bound reset ports -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)

variable (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))

/-- The original retained reset reads and preserves the same paid prepared offset. -/
private lemma paid_first_reset_offset_support :
    let bank := firstBank base capacity scalarWidth empty params within odd nontrivial
    let retained := firstRetainedBank base capacity scalarWidth empty params within odd nontrivial
    let offset := firstRetainedOffset base capacity scalarWidth empty
    let current := paidRetainedState base capacity scalarWidth empty services input environment
      Reference state
    let reset := retainedWindowReset bank (scalarWidth + 4) (originalFirstIndex scalarWidth).start
      (first_window_within capacity scalarWidth) services
    OffsetSupport retained offset
      (MatchesPaidStore base capacity scalarWidth empty services input environment Reference state)
      (reset.execute environment Reference current) := by
  let index := originalFirstIndex scalarWidth
  let bank := firstBank base capacity scalarWidth empty params within odd nontrivial
  let current := paidRetainedState base capacity scalarWidth empty services input environment
    Reference state
  let original := paidPreparedState base capacity scalarWidth empty services input environment
    Reference state
  have supported := paid_retained_offset_support base capacity scalarWidth empty params within
    odd nontrivial services input environment Reference state
  exact retained_window_offset_support bank index.start (first_window_within capacity scalarWidth)
    (firstOffset base capacity scalarWidth empty) services environment Reference original current
    supported

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
