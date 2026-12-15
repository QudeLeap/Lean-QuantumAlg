/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.MeasuredColumnNormal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Index.Mask

/-! # The native measured action and protected reads of one original mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset

noncomputable section

private structure ScheduledPathPaidNativeReadoutInput (R : Register) (kept : Prop) where
  action : MeasuredActionProof R
  protectedReads : kept

private def pack_scheduled_path_paid_native_readout_input
    {R : Register} {kept : Prop}
    (action : MeasuredActionProof R) (protectedReads : kept) :
    ScheduledPathPaidNativeReadoutInput R kept :=
  @ScheduledPathPaidNativeReadoutInput.mk R kept action protectedReads

private def scheduled_path_paid_native_readout_input
    {R : Register} {Mask Point Raw Readout : Type} {Domain : Prop}
    (representation : Mask = (Point × Raw))
    (decode : Raw → Readout)
    (execute : Point → Readout → Domain → MeasuredActionProof R)
    (admitted : Domain) {Keeps : Mask → Prop}
    (keeps : ∀ mask : Mask, Keeps mask)
    (mask : Mask) : ScheduledPathPaidNativeReadoutInput R (Keeps mask) :=
  let paired : Point × Raw := cast representation mask
  let action : MeasuredActionProof R :=
    @retry_native_apply_mask Point Raw Readout (MeasuredActionProof R) decode
      (fun point readout => execute point readout admitted) paired
  let protectedReads : Keeps mask := keeps mask
  @pack_scheduled_path_paid_native_readout_input R (Keeps mask) action protectedReads

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
