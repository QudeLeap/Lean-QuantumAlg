/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.AffineGeometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.Cursor.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source

/-! # The real retry ports give the original scheduled window geometry -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

private lemma retry_phase_ports_coordinates (index : WindowIndex (Nat.add scalarWidth 4)) :
    let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
    ports.stream = index.stream ∧ ports.start = index.start :=
  ⟨rfl, rfl⟩

private def actual_retry_phase_ports (position : ChronologicalPosition scalarWidth) :=
  let total := Nat.add scalarWidth 4
  let index := @chronologicalIndex total position
  let active := index.queryHighRemaining capacity + index.queryLowWidth capacity + 1
  let ctx := RetryContext base capacity scalarWidth empty
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let coordinates := retry_phase_ports_coordinates base capacity scalarWidth empty params within
    odd nontrivial index
  let selected := @ScheduledPhasePorts.mk ctx total active capacity position ports
  PLift.up (selected coordinates.1 coordinates.2 rfl)

private def actual_retry_affine_geometry
    (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (services : ClassicalOracleModel) (Reference : Register) (external : Reference.Index) :=
  let position := @OriginalAffineColumnInputs.position params capacity scalarWidth data
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd
    nontrivial position
  let aligned := actual_retry_phase_ports base capacity scalarWidth empty params within odd
    nontrivial position
  affine_geometry_for_window_ports data bank ports aligned.down (fun _ => rfl)
    services Reference external

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
