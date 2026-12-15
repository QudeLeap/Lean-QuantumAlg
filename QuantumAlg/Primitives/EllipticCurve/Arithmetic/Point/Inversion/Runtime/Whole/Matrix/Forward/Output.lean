/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Values.Core
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Original.Word

/-!
# Original output correction at the actual forward core boundary

Paid preparation and the actual main, Fold, length and core records supply
the original reflection pivot to output correction. The resulting matrix
retains both flags, the internal reflection control and the complete physical
placement, for either role and every quantum label.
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

/-- An original plus read fixes the exact output word on an arbitrary classical Store. -/
private lemma forward_output_original_matrix (core : Store ctx)
    (plusRead : (core.read (readWord refs.plus)).toNat = modulus + 1)
    (scratchPlus : scratch.key ≠ refs.plus.key)
    (environment : OracleModel.empty.Interpretation) :
    OutputCode.forwardOperator (services := services) role within sameWires refs scratch
        core environment =
      OutputCode.correctionWordMatrix (w := w) (width := modulus.size) (ctx := ctx)
        role within sameWires false (FoldSourceProgram.reflectionPivot modulus) environment := by
  have positive : 0 < (FoldSourceProgram.reflectionPivot modulus).val :=
    Nat.zero_lt_succ modulus
  have fits : (FoldSourceProgram.reflectionPivot modulus).val <
      2 ^ (modulus.size + 3) := (FoldCode.original_pivots_fit modulus).1
  have plusSeparate : scratch.key ∉ (readWord refs.plus).storageKeys := by
    simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using scratchPlus
  exact OutputCode.output_correction_operator_matrix (w := w) (width := modulus.size)
    (ctx := ctx) (services := services) role within sameWires refs scratch false core
    (FoldSourceProgram.reflectionPivot modulus) positive fits plusRead plusSeparate environment

/-- The actual post-core Store selects the original full-bank output word with exact phase. -/
lemma whole_forward_output_original_matrix (separate : Constants.Separate refs)
    (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let main := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
        (Runtime.sourceLoadChunks within) prepared
    let folded := (FoldCode.forwardRecord (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch main).1
    let length := sourceStore (w := w) (width := modulus.size) (ctx := ctx)
      (services := services) role within sameWires refs scratch false
        (initialLengthBody modulus.size (Nat.succ w)) folded
    let core := (coreRecord (w := w) (width := modulus.size) (ctx := ctx) (services := services)
      role within sameWires false length).1
    OutputCode.forwardOperator (services := services) role within sameWires refs scratch
        core environment =
      OutputCode.correctionWordMatrix (w := w) (width := modulus.size) (ctx := ctx)
        role within sameWires false (FoldSourceProgram.reflectionPivot modulus) environment := by
  have values := whole_prepared_core_values (w := w) (width := modulus.size) (ctx := ctx)
    (services := services) role within sameWires refs scratch separate store scratchPlus scratchHalf
  intro prepared main folded length core
  exact forward_output_original_matrix (w := w) (ctx := ctx) (services := services)
    role modulus within sameWires refs scratch core (values.1.trans (congrArg Nat.succ read))
    scratchPlus environment

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
