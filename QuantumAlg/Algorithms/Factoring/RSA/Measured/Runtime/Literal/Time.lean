/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime

/-! # The explicit duration allowance of the actual chronological RSA program -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

private def literalStreamTime (width bits : Nat) : Nat :=
  let row := (14 * width - 23) + (54 * width - 90) + (12 * width - 16)
  bits * ((2 * width * row + 3 * width) + 3) + (bits * 0 + Nat.choose bits 2)

/-- Independent duration includes the two actual streams and two physical resets per member. -/
def literalQuantumTime (N additionalMembers count : Nat) : Nat :=
  let width := Nat.clog 2 (N + 1)
  let m := Nat.clog 2 N / 2 + 1
  let ell := (m + 1) / 2
  let member := literalStreamTime width (ell + m) + literalStreamTime width ell + 2
  if count = 0 then 0 else 1 + count * ((additionalMembers + 2) * member)

/-- The exact same supported-path bound can be emitted by its scalar arithmetic. -/
lemma operativeTime_eq_literal
    {batchExtra : Nat} [configuration : Configuration batchExtra] (N count : Nat) :
    (if count = 0 then 0 else runOddQuantumTimeBound N count) =
      literalQuantumTime N Configuration.additionalMembers count := rfl

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
