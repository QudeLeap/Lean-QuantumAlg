/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Offset.Keys.Reload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.TransportedResultKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Window

/-! # The real retry arithmetic work cells leave the carried offset untouched -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def RetryWindowOffsetWorkFree (position : ChronologicalPosition scalarWidth) : Prop :=
  let index := @chronologicalIndex (Nat.add scalarWidth 4) position
  let frame := retry_paid_work_frame base capacity scalarWidth empty params within odd
    nontrivial index
  let observed := retry_window_offset_ref base capacity scalarWidth empty
  KeysSeparated frame.workKeys observed.storageKeys

private lemma retry_window_work_keeps_offset (position : ChronologicalPosition scalarWidth) :
    RetryWindowOffsetWorkFree base capacity scalarWidth empty params within odd nontrivial
      position :=
  let index := @chronologicalIndex (Nat.add scalarWidth 4) position
  let work := original_retry_work_keys base capacity scalarWidth empty params within odd
    nontrivial index
  let read := retry_offset_read_keys base capacity scalarWidth empty
  let old := chronological_offset_work_free base capacity scalarWidth empty params within odd
    nontrivial position
  key_separation_of_same_lists work read old

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
