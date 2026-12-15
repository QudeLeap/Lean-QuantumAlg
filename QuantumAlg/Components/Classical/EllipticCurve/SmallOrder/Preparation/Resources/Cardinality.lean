/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Supported
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Resources
import Lean.Elab.Tactic.Omega

/-! # A syntactic bound including every slot of the small-order arm -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder

open Execution

noncomputable section

variable (model : ExecutionModel) [BitWord.Selected model]

def Cutoff.comparison (s : Nat) : Nat := (s + 1) * 2 + 2

/-- The capacity test alone charges two instructions per literal bit, then two comparisons. -/
lemma Cutoff.envelope_card (capacity : Nat) :
    (Cutoff.envelope model capacity).card = (capacity + 1) * 2 + 2 := by
  simp only [Cutoff.envelope, ConstantWord.envelope, ResourcePool.scale, Multiset.card_nsmul,
    Multiset.card_add]
  rfl

/-- A scan slot includes two point unpacks, equality logic, a full addition and an increment. -/
lemma Scan.roundEnvelope_card_le (width capacity : Nat) :
    (Scan.roundEnvelope model width capacity).card ≤ 30 * width + 157 := by
  simp only [Scan.roundEnvelope, Multiset.card_add]
  change 8 + (_ + 1) ≤ _
  have addition := Add.Native.Runtime.additionEnvelope_card_le model width
  omega

/-- Include the modulus copy and the resize and pack of the wider checked output. -/
def Prefix.scanCost (w s : Nat) : Nat := Cutoff.comparison s +
  (1 + (s * 2 + (1 + 2) + (scanBound s * (30 * w + 157) + 2)))

lemma Prefix.envelope_card_le (w s : Nat) :
    (Prefix.envelope model w s).card ≤ Prefix.scanCost w s := by
  have rounds := Nat.mul_le_mul_left (scanBound s) (Scan.roundEnvelope_card_le model w s)
  simp only [Prefix.envelope, Cutoff.envelope_card, Scan.Input.envelope, Scan.envelope,
    Scan.initializationEnvelope, ConstantWord.envelope, ResourcePool.scale, Multiset.card_add,
    Multiset.card_nsmul, Scan.Finish.envelope, ite_eq_right (show s + 4 ≠ s by omega)]
  exact Nat.add_le_add (Nat.le_refl (Cutoff.comparison s)) (Nat.add_le_add (Nat.le_refl 1)
    (Nat.add_le_add (Nat.le_refl (s * 2 + (1 + 2))) (Nat.add_le_add rounds (Nat.le_refl 2))))

lemma Preparation.envelope_card_le (w s rows : Nat) :
    (Preparation.envelope model w s rows).card ≤
      Prefix.scanCost w s + OffsetPoint.Runtime.Preparation.setupCost w s rows := by
  rw [Preparation.envelope, Multiset.card_add]
  exact Nat.add_le_add (Prefix.envelope_card_le model w s)
    (OffsetPoint.Runtime.Preparation.envelope_card_le model w s rows)

lemma Preparation.largeEnvelope_card_le (w s rows : Nat) :
    (Preparation.largeEnvelope model w s rows).card ≤
      Cutoff.comparison s + OffsetPoint.Runtime.Preparation.setupCost w s rows := by
  rw [Preparation.largeEnvelope, Multiset.card_add, Cutoff.envelope_card]
  exact Nat.add_le_add (Nat.le_refl _) (OffsetPoint.Runtime.Preparation.envelope_card_le
    model w s rows)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder
