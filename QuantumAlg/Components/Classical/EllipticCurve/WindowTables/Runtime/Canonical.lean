/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Runtime.Values

/-!
# Exact canonical field values in the same complete runtime table

Every full physical source word reads the original field column at its
entire address. Its natural value is exact and strictly below the modulus.
The existing table-value relation concerns the same returned Store; no
quantum support or executable action is assumed here.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame

noncomputable section
open Execution ClassicalAlgorithms.EllipticCurve EncodedBit.WindowLookup

variable {ctx : RuntimeCtx .quantum} {wordWidth addressWidth : Nat}
  (frame : TableFrame ctx wordWidth (2 ^ (addressWidth + 1)))

private lemma wordEncoding_val (word : CShape.Word wordWidth) :
    (RuntimeTable.wordEncoding word).val = word.toNat := by
  cases word
  rfl

/-- Every stored full word has exactly the original field-column natural value. -/
lemma runtimeTableValue_val (curve : CurveSpec wordWidth) (point : Point curve)
    (store : Store ctx) (values : TableValue curve frame point store)
    (column : Fin 5) (top : Bool) (address : Fin (2 ^ addressWidth)) :
    (RuntimeTable.tableValue (width := addressWidth) (wordWidth := wordWidth)
      (store.read (frame.runtimeSource (wordWidth := wordWidth)
        (addressWidth := addressWidth) column)) top address).val =
      (pointFiveColumns curve
        ((RuntimeTable.index (width := addressWidth) top address).val • point) column).val := by
  rw [frame.runtimeTableValue_eq_pointWord curve point store values column top address]
  change (RuntimeTable.wordEncoding
    (pointFiveWords curve
      ((RuntimeTable.index (width := addressWidth) top address).val • point) column)).val = _
  rw [wordEncoding_val, pointFiveWords_toNat]

/-- Every complete stored source word is a canonical residue, including zero rows. -/
lemma runtimeTableValue_canonical (curve : CurveSpec wordWidth) (point : Point curve)
    (store : Store ctx) (values : TableValue curve frame point store)
    (column : Fin 5) (top : Bool) (address : Fin (2 ^ addressWidth)) :
    (RuntimeTable.tableValue (width := addressWidth) (wordWidth := wordWidth)
      (store.read (frame.runtimeSource (wordWidth := wordWidth)
        (addressWidth := addressWidth) column)) top address).val <
      curve.field.modulus := by
  let _ : NeZero curve.field.modulus :=
    ⟨Nat.ne_of_gt (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos curve.field)⟩
  rw [frame.runtimeTableValue_val curve point store values column top address]
  exact ZMod.val_lt _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
