/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Syntax

/-! # Selection and gate count for a padded loading word, independent of its native encoding -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime

noncomputable section

open EncodedBit Execution
variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width capacity : Nat} (within : width ≤ capacity) (index : Fin (width + 3))

private def loadChunkWithArm {width capacity : Nat} (within : width ≤ capacity)
    (index : Fin (width + 3)) (arm : List (GateSpec encoding)) :
    StoredNative.Chunk encoding capacity :=
  if payload : index.val < width then
    ⟨some ⟨index.val, Nat.lt_of_lt_of_le payload within⟩, if 3 ≤ index.val then arm else []⟩
  else
    ⟨none, if 3 ≤ index.val ∧ index.val = width + 2 then arm else []⟩

private lemma load_arm_length (gate : GateSpec encoding) :
    (loadChunkWithArm within index [gate]).gates.length ≤ 1 := by
  unfold loadChunkWithArm
  split_ifs <;> simp

private lemma selected_load_arm {ctx : RuntimeCtx .quantum} (gate : GateSpec encoding)
    (inputs : Fin capacity → CInputRef ctx .bit) (store : Store ctx) (value : Nat → Bool)
    (reads : ∀ i, (store.read (inputs i)).toBool = value i.val) :
    StoredNative.selected inputs (loadChunkWithArm within index [gate]) store =
      if (if 3 ≤ index.val then
        if index.val < width then value index.val else decide (index.val = width + 2)
        else false) then [gate] else [] := by
  unfold loadChunkWithArm
  by_cases payload : index.val < width
  · simp only [dite_eq_left payload, StoredNative.selected]
    rw [reads]
    by_cases main : 3 ≤ index.val
    · simp [main, payload]
    · simp [main]
  · simp only [dite_eq_right payload, StoredNative.selected]
    by_cases main : 3 ≤ index.val
    · by_cases marker : index.val = width + 2 <;> simp [main, marker, payload]
    · simp [main]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Runtime
