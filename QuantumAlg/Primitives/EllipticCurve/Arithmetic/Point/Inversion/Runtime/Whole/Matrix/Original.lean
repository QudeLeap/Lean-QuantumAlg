/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Factorization
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Forward.Fold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Backward.Fold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Forward.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Matrix.Backward.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Values.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Matrix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Matrix.Adjoint

/-!
# The actual chronological whole operator is the complete original EEA matrix

Every paid source stage reads its own real incoming Store. Full input frame
facts preserve the original modulus through the forward unload and fresh
reverse main boundaries. The shared source matrix interface handles both
directions and all three source kinds. The two whole equations retain every
physical label and exact phase without assuming an initialized quantum state.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

variable {w : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}

private lemma source_matrix_of_directed_word {width : Nat}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (expected : List (GateSpec (RuntimeBank.prefixEncoding w)))
    (selected : StoredNative.word (Runtime.modulusInputs refs.input)
      (directed role within backwards body) store =
        if backwards then expected.reverse else expected)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    sourceOperator (services := services) role within sameWires refs scratch backwards body
        store environment =
      if backwards then
        star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires expected).matrix
          environment)
      else (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires expected).matrix
        environment := by
  let interpreted := fun gates : List (GateSpec (RuntimeBank.prefixEncoding w)) =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have physical := whole_directed_source_word role within backwards
    (Runtime.modulusInputs refs.input) body store
  have actual := whole_source_operator_word (services := services) role within sameWires
    refs scratch backwards body store scratchInput environment
  have picked := actual.trans (congrArg interpreted (physical.symm.trans selected))
  cases backwards with
  | false => exact picked
  | true =>
      have reversed := FoldCode.fold_bankWord_reverse_matrix (w := w) (ctx := ctx)
        sameWires expected environment
      exact picked.trans reversed

private lemma main_source_original_matrix
    (role : FoldPlacement.Role) (modulus : Nat) (within : modulus.size ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (backwards : Bool) (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    let native := (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (sourceRoleWord role within (Work1Constant.gates modulus.size
        (BitVec.equivFin (InitialPortProgram.mask modulus))))).matrix environment
    sourceOperator (services := services) role within sameWires refs scratch backwards
      (Runtime.sourceLoadChunks within) store environment =
        if backwards then star native else native := by
  exact source_matrix_of_directed_word (services := services)
    role within sameWires refs scratch backwards (Runtime.sourceLoadChunks within) store
    (sourceRoleWord role within (Work1Constant.gates modulus.size
      (BitVec.equivFin (InitialPortProgram.mask modulus))))
    (whole_directed_main_word modulus w role within backwards refs.input store read)
    scratchInput environment

private lemma length_source_original_matrix {width : Nat}
    (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (backwards : Bool) (store : Store ctx)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    let native := (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (sourceRoleWord role within (InitialLengthWrite.gates width))).matrix environment
    sourceOperator (services := services) role within sameWires refs scratch backwards
      [⟨none, InitialLengthWrite.gates width⟩] store environment =
        if backwards then star native else native := by
  exact source_matrix_of_directed_word (services := services)
    role within sameWires refs scratch backwards [⟨none, InitialLengthWrite.gates width⟩] store
    (sourceRoleWord role within (InitialLengthWrite.gates width))
    (whole_directed_length_word role within backwards (Runtime.modulusInputs refs.input) store)
    scratchInput environment

private lemma unload_source_original_matrix
    (role : FoldPlacement.Role) (modulus : Nat) (within : modulus.size ≤ w + 1)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (backwards : Bool) (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    let native := (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
      (sourceRoleWord role within (OutputPortProgram.gates modulus))).matrix environment
    sourceOperator (services := services) role within sameWires refs scratch backwards
      (UnloadSource.outputChunks within) store environment =
        if backwards then star native else native := by
  exact source_matrix_of_directed_word (services := services)
    role within sameWires refs scratch backwards (UnloadSource.outputChunks within) store
    (sourceRoleWord role within (OutputPortProgram.gates modulus))
    (whole_directed_unload_word modulus w role within backwards refs.input store read)
    scratchInput environment

private lemma six_matrix_factors {R : Register}
    {a b c d e f a' b' c' d' e' f' result : UnitaryOperator R}
    (first : a = a') (second : b = b') (third : c = c')
    (fourth : d = d') (fifth : e = e') (sixth : f = f')
    (factor : result = a' * b' * c' * d' * e' * f') :
    a * b * c * d * e * f = result :=
  let pair := matrix_product_congr first second
  let four := matrix_product_congr (matrix_product_congr pair third) fourth
  (matrix_product_congr (matrix_product_congr four fifth) sixth).trans factor.symm

private lemma retained_modulus {n : Nat} {a b : CShape.Value (.unsignedWord n)}
    {m : Nat} (same : a = b) (read : b.toNat = m) : a.toNat = m :=
  (congrArg (fun value : CShape.Value (.unsignedWord n) => value.toNat) same).trans read

variable (role : FoldPlacement.Role) (modulus : Nat) (nontrivial : 1 < modulus)
  (within : modulus.size ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The actual paid forward chronology equals the full original program on all physical labels. -/
lemma whole_prepared_forward_original_matrix (separate : Constants.Separate refs)
    (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    forwardOperator (services := services) role within sameWires refs scratch prepared environment =
      (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within original)).matrix environment := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  let main : Store ctx := sourceStore (services := services) role within sameWires refs scratch
    false (Runtime.sourceLoadChunks within) prepared
  let folded : Store ctx :=
    (FoldCode.forwardRecord (services := services) role within sameWires refs scratch main).1
  let length : Store ctx := sourceStore (services := services) role within sameWires refs scratch
    false (initialLengthBody modulus.size (Nat.succ w)) folded
  let core : Store ctx :=
    (coreRecord (services := services) role within sameWires false length).1
  let output : Store ctx :=
    (OutputCode.forwardRecord (services := services) role within sameWires refs scratch core).1
  have preparedInput := Constants.prepare_input (model := StoredBits.model services)
    refs separate store false
  have originalPrepared :=
    retained_modulus preparedInput read
  have outputInput := whole_prepared_forward_unload_input (w := w) (width := modulus.size)
    (ctx := ctx) (services := services) role within sameWires refs scratch
    separate store scratchInput
  have originalOutput :=
    retained_modulus outputInput read
  have mainMatrix := main_source_original_matrix (services := services)
    role modulus within sameWires refs scratch false prepared originalPrepared
    scratchInput environment
  have foldMatrix := whole_forward_fold_original_matrix (w := w) (ctx := ctx)
    (services := services) role modulus within sameWires refs scratch
    separate store read scratchPlus scratchHalf environment
  have lengthMatrix := length_source_original_matrix (services := services)
    role within sameWires refs scratch false folded scratchInput environment
  have outputMatrix := whole_forward_output_original_matrix (w := w) (ctx := ctx)
    (services := services) role modulus within sameWires refs scratch
    separate store read scratchPlus scratchHalf environment
  have unloadMatrix := unload_source_original_matrix (services := services)
    role modulus within sameWires refs scratch false output originalOutput
    scratchInput environment
  exact six_matrix_factors unloadMatrix outputMatrix
    (Eq.refl (coreOperator role within sameWires false environment))
    lengthMatrix foldMatrix mainMatrix
    (whole_original_program_factors (w := w) (ctx := ctx)
      role modulus nontrivial within sameWires environment)

/-- Fresh reverse chronology gives the original full adjoint using its own returned Stores. -/
lemma whole_prepared_backward_original_matrix (separate : Constants.Separate refs)
    (store : Store ctx) (read : (store.read refs.input).toNat = modulus)
    (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (scratchPlus : scratch.key ≠ refs.plus.key) (scratchHalf : scratch.key ≠ refs.half.key)
    (environment : OracleModel.empty.Interpretation) :
    let prepared := (Constants.prepareStep (model := StoredBits.model services) refs store false).1
    let original := match role with
      | .normal => ControlledResidentNormal.program modulus nontrivial
      | .reuse => ControlledResidentReuse.forward modulus nontrivial
    backwardOperator (services := services) role within sameWires refs scratch
        prepared environment =
      star ((unitaryOfEqualWires
        (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires (bankCore within original)).matrix environment) := by
  let prepared : Store ctx :=
    (Constants.prepareStep (model := StoredBits.model services) refs store false).1
  let unload : Store ctx := sourceStore (services := services) role within sameWires refs scratch
    true (UnloadSource.outputChunks within) prepared
  let output : Store ctx :=
    (OutputCode.backwardRecord (services := services) role within sameWires refs scratch unload).1
  let core : Store ctx :=
    (coreRecord (services := services) role within sameWires true output).1
  let length : Store ctx := sourceStore (services := services) role within sameWires refs scratch
    true (initialLengthBody modulus.size (Nat.succ w)) core
  let folded : Store ctx :=
    (FoldCode.backwardRecord (services := services) role within sameWires refs scratch length).1
  have preparedInput := Constants.prepare_input (model := StoredBits.model services)
    refs separate store false
  have originalPrepared :=
    retained_modulus preparedInput read
  have foldedInput := whole_prepared_backward_main_input (w := w) (width := modulus.size)
    (ctx := ctx) (services := services) role within sameWires refs scratch
    separate store scratchInput
  have originalFolded :=
    retained_modulus foldedInput read
  have mainMatrix := main_source_original_matrix (services := services)
    role modulus within sameWires refs scratch true folded originalFolded
    scratchInput environment
  have foldMatrix := whole_backward_fold_original_adjoint (w := w) (ctx := ctx)
    (services := services) role modulus within sameWires refs scratch
    separate store read scratchInput scratchPlus scratchHalf environment
  have lengthMatrix := length_source_original_matrix (services := services)
    role within sameWires refs scratch true core scratchInput environment
  have outputMatrix := whole_backward_output_original_adjoint (w := w) (ctx := ctx)
    (services := services) role modulus within sameWires refs scratch
    separate store read scratchPlus environment
  have unloadMatrix := unload_source_original_matrix (services := services)
    role modulus within sameWires refs scratch true prepared originalPrepared
    scratchInput environment
  exact six_matrix_factors mainMatrix foldMatrix lengthMatrix
    (Eq.refl (coreOperator role within sameWires true environment))
    outputMatrix unloadMatrix
    (whole_original_program_adjoint_factors (w := w) (ctx := ctx)
      role modulus nontrivial within sameWires environment)

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
