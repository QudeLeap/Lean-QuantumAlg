/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Boundary

/-!
# Label conditions of the actual lookup, arithmetic and unlookup

These conditions concern complete labels and the same source table. They
contain no operator, path, resource bound or assumed arithmetic implementation.
The arithmetic output is the existing native body applied to the actual load.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit EncodedBit.WindowLookup

/-- The three exact label conditions consumed by the actual measured query. -/
structure LabelConditions {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (highRemaining lowWidth : Nat)
    (bounded : highRemaining + lowWidth ≤ 15) (fits : 2 ^ lowWidth ≤ w)
    (occurrence : Fin 6)
    (table : Bool → Fin (2 ^ (highRemaining + lowWidth)) → Fin (2 ^ w))
    (initial : RuntimeBank.Prefix w) : Prop where
  /-- The original selector systems are clean before loading. -/
  lookupClean :
    ((Window.selector (w + 1) stream (highRemaining + lowWidth) bounded).prepend
      (RuntimeWorkspace.encoding w)).CleanFrom 0 initial
  /-- The actual native output belongs to the same loaded table graph. -/
  graph :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).Graph (splitTable table)
      (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
        occurrence (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial))
  /-- The high selector systems are clean at the actual unlookup input. -/
  unlookupClean :
    ((Window.unlookup (Nat.le_succ w) stream .work1 highRemaining lowWidth bounded fits).prepend
      (RuntimeWorkspace.encoding w)).high.CleanFrom 0
      (runtimeQueryBodyStep w positive stream (highRemaining + lowWidth) bounded
        occurrence (loadedState w stream .work1 highRemaining lowWidth bounded fits table initial))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
