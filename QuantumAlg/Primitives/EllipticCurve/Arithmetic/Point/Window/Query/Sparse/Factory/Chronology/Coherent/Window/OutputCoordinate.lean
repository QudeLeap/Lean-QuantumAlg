/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier.CoordinateSchedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Write.Trace

/-! # The actual output port is the corresponding chronological retained coordinate -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window

private lemma retained_port_is_scheduled_coordinate {ctx : RuntimeCtx .quantum}
    {width active : Nat} (capacity : Nat) (index : WindowIndex width)
    (ports : Ports ctx width active) (stream : ports.stream = index.stream)
    (origin : ports.start = index.start)
    (sameWidth : active = windowSourceWidth capacity (positionForWindowIndex index))
    (bit : Fin active) :
    writtenReadoutCoordinate ports bit = scheduledActualResult capacity index
      (Fin.cast sameWidth bit) := by
  apply Prod.ext stream
  apply Fin.ext
  change ports.start + bit.val = index.start + bit.val
  rw [origin]

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
