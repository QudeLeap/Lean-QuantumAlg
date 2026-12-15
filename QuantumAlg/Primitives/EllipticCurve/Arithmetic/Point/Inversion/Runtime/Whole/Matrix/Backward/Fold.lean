/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Values.Backward
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Backward.Original

/-!
# Original Fold adjoint at the actual backward Fold boundary

The original modulus read determines the constants carried through paid
preparation, reverse unload, reverse output, reverse core and reverse length.
The existing full-bank Fold matrix theorem then applies to the actual final
Store of this prefix, for either physical role and every quantum control label.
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

/-- The real backward Fold action is the original literal native Fold adjoint, with exact phase. -/
lemma whole_backward_fold_original_adjoint (separate : Constants.Separate refs) (store : Store ctx)
    (read : (store.read refs.input).toNat = modulus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let unload := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch true
        (UnloadSource.outputChunks within) prepared
    let output := (OutputCode.backwardRecord (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch unload).1
    let core := (coreRecord (w := w) (width := modulus.size) (ctx := ctx) (services := services)
      role within sameWires true output).1
    let length := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch true
        [⟨none, InitialLengthWrite.gates modulus.size⟩] core
    FoldCode.backwardOperator (services := services) role within sameWires refs scratch
        length environment =
      star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (FoldPlacement.word role within (FoldProgram.sourceGates modulus))).matrix
          environment) := by
  have values := whole_prepared_backward_fold_values (w := w) (width := modulus.size)
    (ctx := ctx) (services := services) role within sameWires refs scratch separate store
      scratchInput scratchPlus scratchHalf
  dsimp only at values ⊢
  refine FoldCode.backward_original_matrix (w := w) (ctx := ctx) (services := services)
    role modulus within sameWires refs scratch _ ?_ ?_ separate
    scratchHalf scratchPlus environment
  · exact values.1.trans (congrArg (fun number : Nat => number + 1) read)
  · exact values.2.1.trans (congrArg (fun number : Nat => number / 2 + 1) read)

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
