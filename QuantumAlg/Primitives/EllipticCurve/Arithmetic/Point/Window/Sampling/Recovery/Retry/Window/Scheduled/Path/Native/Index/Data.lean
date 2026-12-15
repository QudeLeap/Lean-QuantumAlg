/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Source.Advance
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source

/-! # The original offset and source witness at the actual retry index -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset

noncomputable section

private def retry_native_position_at_index (scalarWidth : Nat)
    (index : WindowIndex (Nat.add scalarWidth 4)) : ChronologicalPosition scalarWidth :=
  @positionForWindowIndex (Nat.add scalarWidth 4) index

private def retry_native_before_cut (scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) : Nat :=
  @Sampling.windowSourceStart (Nat.add scalarWidth 4) position

private def retry_native_after_cut (scalarWidth : Nat)
    (position : ChronologicalPosition scalarWidth) : Nat :=
  @Sampling.windowSourceLater (Nat.add scalarWidth 4) position

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel) {History : Type}
  (entry : AffinePointNativeRecord (outer := RetryContext base capacity scalarWidth empty)
    services History)

private def retry_native_entry_offset : CShape.Value (PointEquality.RawPointShape capacity) :=
  entry.1.read (.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef)

private def retry_native_data_at_index (params : Arithmetic.Sparse.Parameters)
    (witness : Input.Witness capacity scalarWidth) (branch : originalCompleteBranch scalarWidth)
    (index : WindowIndex (Nat.add scalarWidth 4))
    (field : Arithmetic.Sparse.modulus params = witness.curve.field.modulus)
    (large : FirstWindowLargeOrder witness)
    (valid : rawOffsetDomain witness (retry_native_entry_offset base capacity scalarWidth
      empty services entry))
    (good : originalFirstGoodEvent witness (retry_native_entry_offset base capacity scalarWidth
      empty services entry) branch = true) :
    OriginalAffineColumnInputs params capacity scalarWidth :=
  let offset := retry_native_entry_offset base capacity scalarWidth empty services entry
  let position := retry_native_position_at_index scalarWidth index
  @OriginalAffineColumnInputs.mk params capacity scalarWidth witness offset branch position
    field large valid good

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
