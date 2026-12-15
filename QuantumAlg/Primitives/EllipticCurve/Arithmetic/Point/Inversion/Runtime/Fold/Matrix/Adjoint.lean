/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.NativeWord
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Adjoint

/-!
# Exact adjoints of fresh paid Fold native phases

These equalities compare operators at the same actual incoming Store. Each
direction is the existing paid supplied-scratch program with fresh reads and
clears. The negative phase first performs its actual classical mutation.
Neither the circuit nor its classical history is adjointed. A complete Fold
comparison must still transport the real reads through all preceding Stores.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldCode

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

private lemma fold_bankWord_reverse_matrix
    (gates : List (GateSpec (RuntimeBank.prefixEncoding w)))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates.reverse).matrix
        environment =
      star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix
        environment) := by
  simp only [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix]
  rw [programList_reverse_matrix (Runtime.bank_encoding_total w)]
  exact UnitaryOperator.unitaryOperator_reindex_star _ _

/-- Fresh reads and clears implement the exact native adjoint on every full-bank label. -/
lemma fold_native_fresh_reverse_adjoint
    (source : CInputRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ source.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires scratch true source body store environment =
      star (nativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires scratch false source body store environment) := by
  let gates := FoldPlacement.word role within
    (StoredNative.word (FoldHalf.inputs source) body store)
  have forward := fold_native_operator_word (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch false source body store separate
    environment
  have backward := fold_native_operator_word (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch true source body store separate
    environment
  have reversed := fold_bankWord_reverse_matrix (w := w) (ctx := ctx) sameWires gates environment
  exact backward.trans (reversed.trans (congrArg star forward.symm))

/-- Both directions read the same genuinely mutated Store before their fresh native phase. -/
lemma fold_negative_fresh_reverse_adjoint
    (slot : CWriteRef ctx (.unsignedWord ((w + 1) + 3)))
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ (readWord slot).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    negativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires scratch true slot body store environment =
      star (negativeOperator (w := w) (width := width) (ctx := ctx) (services := services)
        role within sameWires scratch false slot body store environment) := by
  exact fold_native_fresh_reverse_adjoint (w := w) (width := width) (ctx := ctx)
    (services := services) role within sameWires scratch (readWord slot) body
    (Constants.Negative.negateStep (model := StoredBits.model services) slot store false).1
    separate environment

end

end Inversion.Runtime.FoldCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
