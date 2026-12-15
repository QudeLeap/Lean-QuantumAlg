/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope

/-! # Actual fresh input separation and compile-time counter width -/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

open Execution

/-- The actual freshly allocated tag cannot alias any structural read of the original input. -/
lemma tag_avoids {kind : ProblemKind} {ctx : RuntimeCtx kind} (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity))) :
    (tagInTag (ctx := ctx) capacity).key ∉ (inputInTag capacity input).storageKeys := by
  change Frame.tagKey ctx ∉ (input.underWorkspace (Frame.tagKey ctx)
    (.unsignedWord (controlWidth capacity)) ctx.canonicalFreshKey_fresh).storageKeys
  rw [CInputRef.storageKeys_underWorkspace]
  exact fun present => ctx.canonicalFreshKey_fresh (input.storageKeys_subset_context present)

/-- Compile-time capacity determines a genuine finite counter large enough for every stored tag. -/
lemma sourceWidth_fits (capacity : Nat) : sourceWidth capacity < 2 ^ controlWidth capacity :=
  Nat.lt_size_self (sourceWidth capacity)

lemma controlWidth_positive (capacity : Nat) : 0 < controlWidth capacity := by
  by_contra nonpositive
  have zero : controlWidth capacity = 0 := by omega
  have fits := sourceWidth_fits capacity
  rw [zero, pow_zero] at fits
  change capacity + 1 < 1 at fits
  omega

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
