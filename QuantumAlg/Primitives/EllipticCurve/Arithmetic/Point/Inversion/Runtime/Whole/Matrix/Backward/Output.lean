/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Original.Word
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Adjoint

/-!
# Original output adjoint at the actual reverse-unload boundary

The fresh reverse output action receives the Store returned by the actual
reverse unload after paid preparation. Its retained plus read selects the
original complete correction word, including both flags and every physical
control label. Only the native word is adjointed; classical records stay fresh.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}

private lemma backward_output_pivot_adjoint {width : Nat}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (store : Store ctx) (pivot : Fin (2 ^ (width + 3) + 1))
    (positive : 0 < pivot.val) (fits : pivot.val < 2 ^ (width + 3))
    (plusRead : (store.read (readWord refs.plus)).toNat = pivot.val)
    (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    OutputCode.backwardOperator (services := services) role within sameWires refs scratch
        store environment =
      star (OutputCode.correctionWordMatrix (w := w) (width := width) (ctx := ctx)
        role within sameWires false pivot environment) := by
  have plusSeparate : scratch.key ∉ (readWord refs.plus).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchPlus
  have actual := OutputCode.output_correction_operator_matrix (w := w) (width := width)
    (ctx := ctx) (services := services) role within sameWires refs scratch true store
    pivot positive fits plusRead plusSeparate environment
  unfold OutputCode.correctionWordMatrix at actual ⊢
  exact actual.trans (FoldCode.fold_bankWord_reverse_matrix (w := w) (ctx := ctx)
    sameWires _ environment)

variable (role : FoldPlacement.Role) (modulus : Nat) (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Fresh output reversal at the actual unload Store is the original complete word's adjoint. -/
lemma whole_backward_output_original_adjoint (separate : Constants.Separate refs)
    (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let unload := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch true
        (UnloadSource.outputChunks within) prepared
    OutputCode.backwardOperator (services := services) role within sameWires refs scratch
        unload environment =
      star (OutputCode.correctionWordMatrix (w := w) (width := modulus.size) (ctx := ctx)
        role within sameWires false (FoldSourceProgram.reflectionPivot modulus) environment) := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  have values := Constants.prepare_values (model := StoredBits.model services)
    refs separate store false
  have unloadRead := sourceStore_slot_value (w := w) (width := modulus.size) (ctx := ctx)
    (services := services) role within sameWires refs scratch true
    (UnloadSource.outputChunks within) prepared refs.plus scratchPlus
  have positive : 0 < (FoldSourceProgram.reflectionPivot modulus).val :=
    Nat.zero_lt_succ modulus
  have fits : (FoldSourceProgram.reflectionPivot modulus).val <
      2 ^ (modulus.size + 3) := (FoldCode.original_pivots_fit modulus).1
  dsimp only
  refine backward_output_pivot_adjoint (w := w) (width := modulus.size) (ctx := ctx)
    (services := services) role within sameWires refs scratch _
    (FoldSourceProgram.reflectionPivot modulus) positive fits ?_ scratchPlus environment
  exact unloadRead.trans (values.1.trans (congrArg (fun number : Nat => number + 1) read))

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
