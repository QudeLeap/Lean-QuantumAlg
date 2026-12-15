/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Original.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Backward

/-!
# Fresh paid prepared Fold reversal equals the original native adjoint

The original readable modulus gives plus and half through the actual four
preparation operations. The theorem interprets the existing fixed program;
it constructs no syntax from that number. It is an exact all-label component
matrix equation, including zero and one, rather than an arithmetic inverse
endpoint or a statement about reversing the classical measurement history.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (modulus : Nat) (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private lemma backward_original_matrix (store : Store ctx)
    (plusValue : (store.read (readWord refs.plus)).toNat = modulus + 1)
    (halfValue : (store.read (readWord refs.half)).toNat = modulus / 2 + 1)
    (separate : Constants.Separate refs)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    backwardOperator (services := services) role within sameWires refs scratch store environment =
      star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (FoldPlacement.word role within (FoldProgram.sourceGates modulus))).matrix
          environment) := by
  have fits := original_pivots_fit modulus
  have halfPositive : 0 < modulus / 2 + 1 := Nat.zero_lt_succ (modulus / 2)
  have plusPositive : 0 < (FoldSourceProgram.reflectionPivot modulus).val :=
    Nat.zero_lt_succ modulus
  have plusFits : (FoldSourceProgram.reflectionPivot modulus).val <
      2 ^ (modulus.size + 3) := fits.1
  have plusRead : (store.read (readWord refs.plus)).toNat =
      (FoldSourceProgram.reflectionPivot modulus).val := plusValue
  have actual := fold_backward_operator_adjoint (w := w) (width := modulus.size) (ctx := ctx)
    (services := services) role within sameWires refs
    scratch separate store (modulus / 2 + 1) (FoldSourceProgram.reflectionPivot modulus)
    halfPositive fits.2 plusPositive plusFits halfValue plusRead scratchHalf scratchPlus environment
  let physical : List (GateSpec (MAU.Addition.Gidney.encoding (modulus.size + 3))) →
      UnitaryOperator ctx.register := fun gates =>
    star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within gates)).matrix environment)
  exact actual.trans (congrArg physical (original_five_word modulus).symm)

/-- Actual paid preparation gives the original complete Fold adjoint under fresh reverse reads. -/
lemma fold_backward_prepared_original_adjoint (separate : Constants.Separate refs)
    (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    backwardOperator (services := services) role within sameWires refs scratch
        (Constants.prepareStep (model := StoredBits.model services) refs store false).1
        environment =
      star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (FoldPlacement.word role within (FoldProgram.sourceGates modulus))).matrix
          environment) := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values : (prepared.read (readWord refs.plus)).toNat = modulus + 1 ∧
      (prepared.read (readWord refs.half)).toNat = modulus / 2 + 1 := by
    have actual := Constants.prepare_values (model := StoredBits.model services)
      refs separate store false
    exact ⟨actual.1.trans (congrArg (fun number : Nat => number + 1) read),
      actual.2.trans (congrArg (fun number : Nat => number / 2 + 1) read)⟩
  exact backward_original_matrix (w := w) (ctx := ctx) (services := services)
    role modulus within sameWires refs scratch prepared values.1 values.2 separate
    scratchHalf scratchPlus environment

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
