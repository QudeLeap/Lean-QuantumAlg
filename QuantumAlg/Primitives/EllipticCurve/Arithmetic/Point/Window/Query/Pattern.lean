/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The six table columns and their actual point-word roles

Both arithmetic backends use the same five arrays and the same six query
occurrences. A loaded word supplies A; each occurrence updates X or Y and
retains the other complete word. This ordering is independent of modulus,
field width, physical capacity and arithmetic implementation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns

/-- The six query occurrences address the same five real arrays, including the final repeat. -/
def column : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 1]

/-- The full loaded word is the source; horizontal and vertical targets alternate. -/
def assignment (occurrence : Fin 6) : PortAssignment :=
  if occurrence.val = 0 ∨ occurrence.val = 2 ∨ occurrence.val = 4 then
    { source := .work1
      target := .work2
      multiplier := .numerator
      source_target := by decide
      source_multiplier := by decide
      target_multiplier := by decide }
  else
    { source := .work1
      target := .numerator
      multiplier := .work2
      source_target := by decide
      source_multiplier := by decide
      target_multiplier := by decide }

/-- Every occurrence loads the same first work word as its source. -/
lemma assignment_source (occurrence : Fin 6) :
    (assignment occurrence).source = .work1 := by
  unfold assignment
  split_ifs <;> rfl

/-- The complete target word is disjoint from the loaded source word. -/
lemma assignment_target_ne (occurrence : Fin 6) :
    WordPort.work1 ≠ (assignment occurrence).target := by
  have separate := (assignment occurrence).source_target
  rw [assignment_source] at separate
  exact separate

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.QueryColumns
