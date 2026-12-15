/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Hybrid
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Measured
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Windows
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder.Events
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources.Cardinality
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word

/-! # Elementary operation bounds for the two order branches -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical.Elementary

noncomputable section

open Execution EncodedBit
open ClassicalRoutines.EllipticCurve
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

variable (w s : Nat)

open SmallOrder

def comparison := Cutoff.comparison s

def scanCost := Prefix.scanCost w s

def setupCost := OffsetPoint.Runtime.Preparation.setupCost w s (Preparation.windowBaseCount s)

def checkerCost := CandidateCheck.Native.Nearest.storedCheckerCost w s

private lemma full : fullDecision w s ≤ scanCost w s + setupCost w s :=
  Preparation.envelope_card_le (StoredWordInput.model .empty) w s (Preparation.windowBaseCount s)

private lemma large : largeDecision w s ≤ comparison s + setupCost w s :=
  Preparation.largeEnvelope_card_le (StoredWordInput.model .empty) w s
    (Preparation.windowBaseCount s)

private lemma measured {price : Nat} (later : Nat) (hw : scheduleWork w s = price) :
    measuredOperations w s later ≤ measuredWork w s price (checkerCost w s) later := by
  unfold measuredOperations
  rw [hw]
  have c : (checkingPool .empty w s).card ≤ checkerCost w s :=
    CandidateCheck.Native.Nearest.storedCheckerEnvelope_card_le (StoredWordInput.model .empty) w s
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) c)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) c))))
    (Nat.le_refl 1)

/-- Every syntactic path pays the combined preparation and measured allowance. -/
lemma operations_le {price : Nat} (later : Nat) (hw : scheduleWork w s = price) :
    operations w s (later + 1) ≤ scanCost w s + setupCost w s +
      max 2 (measuredWork w s price (checkerCost w s) later) :=
  Nat.add_le_add (full w s) (max_le_max (Nat.le_refl 2) (measured w s later hw))

private lemma above {n threshold a b c d e : Nat}
    (big : threshold < n) (x : b ≤ c) (y : d ≤ e) :
    (if n ≤ threshold then a else b) + (if decide (n ≤ threshold) then 2 else d) ≤ c + e := by
  simp only [decide_eq_true_eq, ite_eq_right (Nat.not_le.mpr big)]
  exact Nat.add_le_add x y

/-- A supported large-order path pays for the comparison, preparation and retries. -/
lemma supported_large_le {price n : Nat} (later : Nat) (hw : scheduleWork w s = price)
    (big : cutoff s < n) :
    supportedOperations w s n (later + 1) ≤ comparison s + setupCost w s +
      measuredWork w s price (checkerCost w s) later :=
  above (a := smallDecision w s) big (large w s) (measured w s later hw)

/-- A supported small-order path only adds two transfers after the bounded scan. -/
lemma supported_small_le {n : Nat} (later : Nat) (small : n ≤ cutoff s) :
    supportedOperations w s n (later + 1) ≤ scanCost w s + 2 := by
  simp only [supportedOperations, supportedWork, selectedDecision, ite_eq_left small,
    decide_eq_true_eq]
  exact Nat.add_le_add_right (Prefix.envelope_card_le (StoredWordInput.model .empty) w s) _

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical.Elementary
