/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Operator.Transport

/-! # The exact operator, paid Store and outcome write at one original record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private structure ScheduledPathNativeRecordAgreement {ctx : RuntimeCtx .quantum}
    {R : Register} (raw native : HilbertOperator R)
    (scheduledPaid nativePaid written expected : Store ctx) : Prop where
  operator : raw = native
  paid : scheduledPaid = nativePaid
  write : written = expected

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
