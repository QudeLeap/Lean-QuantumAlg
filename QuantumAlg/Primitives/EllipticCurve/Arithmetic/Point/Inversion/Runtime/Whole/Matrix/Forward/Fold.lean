/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Values.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Forward
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Original.Word

/-!
# Original Fold word at the actual forward main boundary

The real main source record runs after paid preparation and before Fold.
Its returned Store supplies both original pivots to the existing full-bank
matrix theorem. The literal word, both physical roles and every quantum
label are retained without imposing an initial quantum state.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (modulus : Nat) (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

private lemma forward_fold_original_matrix (store : Store ctx)
    (plusValue : (store.read (readWord refs.plus)).toNat = modulus + 1)
    (halfValue : (store.read (readWord refs.half)).toNat = modulus / 2 + 1)
    (separate : Constants.Separate refs)
    (scratchHalf : scratch.key ≠ refs.half.key) (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    FoldCode.forwardOperator (services := services) role within sameWires refs scratch
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (FoldPlacement.word role within (FoldProgram.sourceGates modulus))).matrix
          environment := by
  have fits := FoldCode.original_pivots_fit modulus
  have halfPositive : 0 < modulus / 2 + 1 := Nat.zero_lt_succ (modulus / 2)
  have plusPositive : 0 < (FoldSourceProgram.reflectionPivot modulus).val :=
    Nat.zero_lt_succ modulus
  have plusFits : (FoldSourceProgram.reflectionPivot modulus).val <
      2 ^ (modulus.size + 3) := fits.1
  have plusRead : (store.read (readWord refs.plus)).toNat =
      (FoldSourceProgram.reflectionPivot modulus).val := plusValue
  have actual := FoldCode.fold_forward_operator_matrix (w := w) (width := modulus.size)
    (ctx := ctx) (services := services) role within sameWires refs scratch separate store
    (modulus / 2 + 1) (FoldSourceProgram.reflectionPivot modulus)
    halfPositive fits.2 plusPositive plusFits halfValue plusRead scratchHalf scratchPlus environment
  let physical : List (GateSpec (MAU.Addition.Gidney.encoding (modulus.size + 3))) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (FoldPlacement.word role within gates)).matrix environment
  exact actual.trans (congrArg physical (FoldCode.original_five_word modulus).symm)

/-- Fold uses the real main record's Store and has the original complete native matrix. -/
lemma whole_forward_fold_original_matrix (separate : Constants.Separate refs) (store : Store ctx)
    (read : (store.read refs.input).toNat = modulus)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let main := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
        (Runtime.sourceLoadChunks within) prepared
    FoldCode.forwardOperator (services := services) role within sameWires refs scratch
        main environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (FoldPlacement.word role within (FoldProgram.sourceGates modulus))).matrix
          environment := by
  have values := whole_prepared_main_values (w := w) (width := modulus.size) (ctx := ctx)
    (services := services) role within sameWires refs scratch separate store scratchPlus scratchHalf
  dsimp only at values ⊢
  refine forward_fold_original_matrix (w := w) (ctx := ctx) (services := services)
    role modulus within sameWires refs scratch _ ?_ ?_ separate
    scratchHalf scratchPlus environment
  · exact values.1.trans (congrArg (fun number : Nat => number + 1) read)
  · exact values.2.trans (congrArg (fun number : Nat => number / 2 + 1) read)

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
