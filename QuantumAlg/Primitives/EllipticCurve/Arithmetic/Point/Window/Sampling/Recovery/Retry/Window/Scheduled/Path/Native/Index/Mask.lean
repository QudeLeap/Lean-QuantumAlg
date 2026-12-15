/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Measured.AtCut

/-! # Typed point and readout arguments for the original indexed action -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (index : WindowIndex (Nat.add scalarWidth 4))

private abbrev RetryNativeIndexPoint :=
  let position := retry_native_position_at_index scalarWidth index
  RetryNativePointAtCut base capacity scalarWidth empty params within odd
    nontrivial services position

private abbrev RetryNativeIndexReadout (capacity scalarWidth : Nat)
    (index : WindowIndex (Nat.add scalarWidth 4)) :=
  RetryNativeCertifiedReadoutAtCut capacity scalarWidth
    (retry_native_position_at_index scalarWidth index)

private abbrev RetryNativeRawIndexReadout (capacity scalarWidth : Nat)
    (index : WindowIndex (Nat.add scalarWidth 4)) :=
  RetryNativeReadoutAtCut capacity scalarWidth (retry_native_position_at_index scalarWidth index)

private def retry_native_index_readout (capacity scalarWidth : Nat)
    (index : WindowIndex (Nat.add scalarWidth 4)) :
    RetryNativeRawIndexReadout capacity scalarWidth index →
    RetryNativeIndexReadout capacity scalarWidth index :=
  retry_native_seed_readout capacity scalarWidth (retry_native_position_at_index scalarWidth index)

private def retry_native_apply_mask {Point Raw Readout Result : Type}
    (decode : Raw → Readout) (action : Point → Readout → Result) (mask : Point × Raw) : Result :=
  action (Prod.fst mask) (decode (Prod.snd mask))

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
