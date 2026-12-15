/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Opening
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.EventLedger

/-! # Literal operation labels for the actual copied-modulus checked inverse -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines.NumberTheory
open Checked.SignedReduction
open ClassicalRoutines.NumberTheory.Checked.Native.Shared
  (sharedCheckedInverseLedger shared_checked_inverse_event_ledger)
open ClassicalRoutines.NumberTheory.XGCD.Native (literal_width_after_widening)

noncomputable section

lemma signedWidth_eq_literal (width : Nat) : signedWidth width = width + 3 :=
  literal_width_after_widening width

/-- Every coordinate is charged on the same checked inverse, including its paid input copy. -/
def literalCheckedInverse (width : Nat) : ResourcePool Model :=
  sharedCheckedInverseLedger Model width

lemma checkedInverse_eq_literal (width : Nat) :
    Checked.Native.Shared.checkedInverseEnvelope Model width = literalCheckedInverse width :=
  shared_checked_inverse_event_ledger Model width

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
