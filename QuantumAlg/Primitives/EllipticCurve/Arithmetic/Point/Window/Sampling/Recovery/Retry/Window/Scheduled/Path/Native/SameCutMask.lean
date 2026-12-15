/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Index.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActiveWidth
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Index.Data
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Index.Mask.Type

/-! # Decoding and rebuilding the original measured mask at the same retry cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical

noncomputable section

private def rebuild_measurement_mask {Original Point Readout Certified : Type}
    (pairCode : Original = (Point × Readout)) (readoutCode : Readout = Certified)
    (mask : Original) :
    let parts := cast pairCode mask
    let toCertified := pairCode.trans (congrArg (Prod Point) readoutCode)
    PLift (cast toCertified.symm (parts.1, Eq.mp readoutCode parts.2) = mask) := by
  subst Original
  subst Certified
  exact @PLift.up _ rfl

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (index : WindowIndex (Nat.add scalarWidth 4))

private def retry_native_reassemble_original_mask :=
  let pairCode := retry_native_index_mask_type base capacity scalarWidth empty params within odd
    nontrivial services index
  let position := retry_native_position_at_index scalarWidth index
  let readoutCode := congrArg Bits (retry_native_cut_active_width capacity scalarWidth position)
  rebuild_measurement_mask pairCode readoutCode

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
