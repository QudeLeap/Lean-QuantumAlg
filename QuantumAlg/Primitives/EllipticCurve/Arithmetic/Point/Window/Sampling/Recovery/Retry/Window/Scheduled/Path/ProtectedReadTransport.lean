/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase

/-! # Transport each protected input read between equal Stores -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma scheduled_path_protected_reads_of_store_eq
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    {original paid scheduled : Store ctx} (same : scheduled = paid)
    (kept : ScheduledPathProtectedReads ports original paid) :
    ScheduledPathProtectedReads ports original scheduled := by
  intro cell isProtected
  let read (store : Store ctx) := store.read (.storage (ports.results cell).toCStorageRef)
  exact (congrArg read same).trans (kept cell isProtected)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
