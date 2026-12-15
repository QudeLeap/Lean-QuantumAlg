/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-!
# Shared interpretation of the complete five-block Fold word

This mathematical word is the common reference for the two independently
proved directions. It does not select or construct the runtime circuit.
Both literal flag instructions and the complete physical placement remain.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec

variable {w width : Nat} {ctx : RuntimeCtx .quantum}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)

private lemma measured_five_factor_matrix {R : Register}
    {a b c d e a' b' c' d' e' result : UnitaryOperator R}
    (head : a = a') (middle : b * c * d = b' * c' * d') (last : e = e')
    (assembled : a' * b' * c' * d' * e' = result) : a * b * c * d * e = result := by
  have join := congrArg₂ (fun x y : UnitaryOperator R => x * y) head middle
  have all := congrArg₂ (fun x y : UnitaryOperator R => x * y) join last
  simp only [mul_assoc] at all assembled ⊢
  exact all.trans assembled

private lemma placed_five_append
    (a b c d e : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    FoldPlacement.word role within ((((a ++ b) ++ c) ++ d) ++ e) =
      ((((FoldPlacement.word role within a ++ FoldPlacement.word role within b) ++
        FoldPlacement.word role within c) ++ FoldPlacement.word role within d) ++
          FoldPlacement.word role within e) := by
  simp only [FoldPlacement.word_append]

private def forwardWord (halfValue : Nat) (reflectionPivot : Fin (2 ^ (width + 3) + 1)) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  (FoldPlacement.word role within
          ((((MAU.Addition.Gidney.packedOffsetGates (width + 3)
              (MAU.Addition.Gidney.extendedNegatedPivot (width + 3) halfValue) ++
            MAU.Addition.Gidney.lowOffsetGates (width + 3)
              (MAU.Addition.Gidney.pivotWord (width + 3) halfValue)) ++
            [.x (MAU.Addition.Gidney.flagBit (width + 3))]) ++
            [.x (MAU.Addition.Gidney.flagBit (width + 3))]) ++
            MAU.Addition.Gidney.biFlipGates (width + 3) reflectionPivot))

private def forwardWordMatrix (halfValue : Nat)
    (reflectionPivot : Fin (2 ^ (width + 3) + 1))
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
    (forwardWord (w := w) (width := width) role within halfValue reflectionPivot)).matrix
      environment

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
