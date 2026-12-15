/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import Mathlib.Data.Nat.Basic

/-! # Arithmetic for stored table scopes, feedback, and measured readout -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

private def feedbackTableStoredSize (table rows nonQueryLimit : Nat) : Nat :=
  5 + (1 + table + (256 + rows + 2 + (107156495607 + nonQueryLimit)))

private lemma scoped_size_adds_table_and_feedback
    (total bank table rows nonQueryLimit : Nat)
    (bankBound : bank ≤ feedbackTableStoredSize table rows nonQueryLimit)
    (tableBound : table ≤ 277241021) (rowsBound : rows ≤ 256)
    (overhead : total ≤ 51352 + bank) :
    total ≤ 107433788500 + nonQueryLimit := by
  unfold feedbackTableStoredSize at bankBound
  omega

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
