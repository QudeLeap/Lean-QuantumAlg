/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.ExceptionalOffsetAveraging.Chronology

/-! # Completed signed window powers when both original exponents fit -/

namespace QuantumAlg.ExceptionalOffsetAveraging.Chronology

open Nat.FixedWidth.Window.Chronology

noncomputable section

private lemma retained_group_powers {G : Type*} [Group G] (base target : G)
    (first second bound : Nat) (firstFits : first < bound) (secondFits : second < bound) :
    base ^ (first % bound) * target⁻¹ ^ (second % bound) =
      base ^ first * (target ^ second)⁻¹ := by
  rw [Nat.mod_eq_of_lt firstFits, Nat.mod_eq_of_lt secondFits, inv_pow]

private lemma signed_window_complete_powers {G : Type*} [Group G]
    (radix windows : Nat) (base target : G) (first second : Nat)
    (firstFits : first < radix ^ windows) (secondFits : second < radix ^ windows) :
    prefixMultiplier (windows + windows)
        (fun pair cursor => Window.selected radix windows pair (paired windows cursor))
        (fun cursor => Window.addend radix windows base target⁻¹ (first, second)
          (paired windows cursor)) (first, second) (windows + windows) =
      base ^ first * (target ^ second)⁻¹ :=
  (windowPrefix_complete radix windows base target⁻¹ (first, second)).trans
    (retained_group_powers base target first second (radix ^ windows) firstFits secondFits)

end

end QuantumAlg.ExceptionalOffsetAveraging.Chronology
