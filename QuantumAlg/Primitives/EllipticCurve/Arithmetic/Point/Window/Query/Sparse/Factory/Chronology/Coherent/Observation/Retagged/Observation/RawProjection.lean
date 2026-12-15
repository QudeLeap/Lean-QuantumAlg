/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Observation.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.PaidView
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Observations

/-! # Read witnesses on the same retagged measured observation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma attached_observation_fields {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register} {Row Value : Type}
    (read : Row → Store ctx → Value) (entryStore : Entry → Store ctx)
    {raw actual : Entry → Mask → HilbertOperator R}
    {rawStore returned readback : Entry → Mask → Store ctx}
    (projection : ∀ entry mask,
      PLift (actual entry mask = raw entry mask) ×
        PLift (returned entry mask = rawStore entry mask))
    (same : ∀ entry mask, returned entry mask = readback entry mask)
    (retained : ∀ row entry mask, read row (readback entry mask) = read row (entryStore entry))
    (entry : Entry) (mask : Mask) :
    let attached := attach_aligned_observation_reads read entryStore projection same retained
      entry mask
    attached.observation = phase_observations_for_records projection entry mask :=
  rfl

private lemma named_paid_reader_observation {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register} {Row Value : Type}
    {raw : Row → Store ctx → Value} {original : Entry → Store ctx}
    (measured : ∀ entry (_mask : Mask), RetaggedObservationWithReads R raw (original entry))
    (read : Row → Store ctx → Value) (same : ∀ row store, raw row store = read row store)
    (entry : Entry) (mask : Mask) :
    (recorded_windows_with_named_reader measured read same entry mask).observation =
      (measured entry mask).observation :=
  rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
