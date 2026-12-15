/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.BiFlip

/-!
# Literal append law for the original internal dirty-control expansion

Work is the original least existing wire selected separately for each native
instruction. Splitting the fixed source word into stored chunks retains those
same choices and all four Toffolis in each source-Toffoli control expansion.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldControl

noncomputable section

open EncodedBit GateSpec BinaryLabelEncoding

/-- The exact original Iter-controlled native lowering, using only its existing arbitrary wires. -/
def word (width : Nat) (large : 3 ≤ width)
    (gates : List (GateSpec (MAU.Addition.HRS.oneDirtyEncoding width))) :
    List (GateSpec (MAU.Addition.Gidney.encoding width)) :=
  controlRightList (fun _ => boolBit) (MAU.Addition.Gidney.oneDirtyBits width)
    MAU.Addition.Gidney.singleBit_wire (MAU.Addition.Gidney.gidneyOneDirtyBits_wire width)
    (by change 5 ≤ 1 + (width + 1); omega) boolBit gates

/-- The fixed chunk boundaries retain precisely the original complete ordered control expansion. -/
lemma word_append (width : Nat) (large : 3 ≤ width)
    (first second : List (GateSpec (MAU.Addition.HRS.oneDirtyEncoding width))) :
    word width large (first ++ second) = word width large first ++ word width large second := by
  induction first with
  | nil => rfl
  | cons gate rest ih =>
      simp only [word, controlRightList, controlWithin, List.cons_append, List.map_cons,
        internalControlPlans, listWithDirtyControlBy] at ih ⊢
      rw [ih]
      exact (List.append_assoc _ _ _).symm

/-- Both actual control branches restore every original borrowed helper with exact amplitudes. -/
lemma word_step (width : Nat) (large : 3 ≤ width)
    (gates : List (GateSpec (MAU.Addition.HRS.oneDirtyEncoding width)))
    (state : MAU.Addition.Gidney.Registers width) :
    stepList (word width large gates) state =
      (state.1, if state.1 then stepList gates state.2 else state.2) :=
  controlRightList_step _ _ _ _ _ _ gates state

end

end Inversion.Runtime.FoldControl

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
