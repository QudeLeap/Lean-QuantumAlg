/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Window.NonGate
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Round

/-! # The actual chronological list determines the non-gate allowance for either round -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit
open AlgorithmGate (NonGateBound)
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

/-- Only public static row data enter the allowance. No path or output is an argument. -/
def scopedSchedulePool : ResourcePool (StoredWordInput.model .empty) :=
  ((Arithmetic.Point.Window.Sampling.schedule 260).map scopedWindowPool).sum

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])

lemma first_schedule_nonGate :
    NonGateBound (p256ScopedWindows base empty .empty) scopedSchedulePool :=
  NonGate.scheduled (p256ScopedWindowAt base empty .empty) scopedWindowPool
    (first_window_nonGate base empty) (Arithmetic.Point.Window.Sampling.schedule 260)

lemma later_schedule_nonGate :
    NonGateBound (p256ScopedLaterWindows base empty .empty) scopedSchedulePool :=
  NonGate.scheduled (p256ScopedLaterWindowAt base empty .empty) scopedWindowPool
    (later_window_nonGate base empty) (Arithmetic.Point.Window.Sampling.schedule 260)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
