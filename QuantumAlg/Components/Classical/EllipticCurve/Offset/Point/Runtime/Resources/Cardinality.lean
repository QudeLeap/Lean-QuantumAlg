/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Cardinality
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-! # Costs of fresh offset sampling and both signed base tables -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve

open Execution Field.Native.Shared Modular.NativePower

noncomputable section

variable (model : ExecutionModel) [BitWord.Selected model]

namespace OffsetPoint.Runtime

def drawCost (width capacity : Nat) : Nat :=
  2 * capacity + 11 + capacity * (2 * (30 * width + 148))

/-- Draw and decode once, then charge both complete additions at every scalar bit. -/
lemma envelope_card_le (width capacity : Nat) :
    (envelope model width capacity).card ≤ drawCost width capacity := by
  unfold drawCost
  have addition := Add.Native.Runtime.additionEnvelope_card_le model width
  have scalar := Nat.mul_le_mul_left capacity (Nat.add_le_add addition addition)
  rw [← two_mul (30 * width + 148)] at scalar
  simp only [envelope, OffsetSampler.Native.envelope, TerminalDecode.envelope,
    ScalarMul.Native.Runtime.Input.envelope, ScalarMul.Native.Runtime.scalarEnvelope,
    ResourcePool.scale, Multiset.card_add, Multiset.card_nsmul]
  change 2 + (1 + (capacity * 2 + 4)) + (1 + (2 + capacity * (_ + _)) + 1) ≤ _
  omega

end OffsetPoint.Runtime

namespace WindowTables.Outer.Preparation.Signed.Runtime

/-- A double includes five additions, one coefficient, four products, three subtractions
and two actual writes. The vector length affects the event labels but not this count. -/
lemma doubleEnvelope_card_le (width length : Nat) :
    (doubleEnvelope model width length).card ≤ 30 * width + 127 := by
  have coefficient := sharedCoefficientEnvelope_card_le model width
  have add : (ResourcePool.ofList (addTrace model width)).card = 5 := rfl
  have sub : (ResourcePool.ofList (subTrace model width)).card = 6 := rfl
  have write : (Accounting.rowWriteEnvelope model width length).card = 1 := rfl
  simp only [doubleEnvelope, doubleSlotEnvelope, Fin.sum_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero, Multiset.card_add, add, sub,
    multiplyEnvelope_card, write]
  omega

/-- Each of the two base arrays has two seed writes and sixteen doublings per new base. -/
lemma envelope_card_le (width baseCount : Nat) :
    (envelope model width baseCount).card ≤ 15 + 2 * (baseCount * (16 * (30 * width + 127))) := by
  have doubles := Nat.mul_le_mul_left baseCount (Nat.mul_le_mul_left 16
    (doubleEnvelope_card_le model width (2 * (baseCount + 1))))
  simp only [envelope, scopeEnvelope, pairedEnvelope, basesEnvelope, Multiset.card_add,
    Multiset.card_nsmul]
  change 3 + (1 + (1 + (6 + (2 * 1 + baseCount * (16 * _) +
    (2 * 1 + baseCount * (16 * _)))))) ≤ _
  omega

end WindowTables.Outer.Preparation.Signed.Runtime

namespace OffsetPoint.Runtime.Preparation

/-- One offset and two arrays of signed window bases. -/
def setupCost (w s rows : Nat) : Nat :=
  drawCost w s + (15 + 2 * (rows * (16 * (30 * w + 127))))

lemma envelope_card_le (w s rows : Nat) :
    (envelope model w s rows).card ≤ setupCost w s rows := by
  rw [envelope, Multiset.card_add]
  exact Nat.add_le_add (OffsetPoint.Runtime.envelope_card_le model w s)
    (WindowTables.Outer.Preparation.Signed.Runtime.envelope_card_le model w rows)

end OffsetPoint.Runtime.Preparation

end

end QuantumAlg.ClassicalRoutines.EllipticCurve
