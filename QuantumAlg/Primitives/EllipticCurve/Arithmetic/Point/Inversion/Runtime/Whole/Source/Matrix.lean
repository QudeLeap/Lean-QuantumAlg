/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Words
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Stages
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Native.BankMatrix
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Adjoint
import all QuantumAlg.Core.Base.Gate.Unitary.Adjoint

/-!
# Actual paid source operators equal the original full physical source programs

The word is interpreted at the true incoming Store. Every paid scratch copy
and clear still belongs to the actual record. Its separation condition is the
structural one supplied by the real fresh scope, without a quantum-cleanliness
or operator-equality premise. Both directions keep the complete native word;
Normal and genuine Reuse use their original distinct physical placements.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned

private lemma reindex_equal {source target : Register}
    (coordinates : source.Index ≃ target.Index)
    {first second : UnitaryOperator source} (same : first = second) :
    UnitaryOperator.reindex (R := source) (S := target) coordinates first =
      UnitaryOperator.reindex (R := source) (S := target) coordinates second := by
  cases same
  rfl

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The selected full physical word is exact in either newly paid direction. -/
lemma whole_source_operator_word (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (separate : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    sourceOperator (services := services) role within sameWires refs scratch backwards body
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (sourceRoleWord role within
            (StoredNative.word (Runtime.modulusInputs refs.input) body store)).reverse
        else sourceRoleWord role within
          (StoredNative.word (Runtime.modulusInputs refs.input) body store))).matrix
        environment := by
  let actualWord : List (GateSpec (RuntimeBank.prefixEncoding w)) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have actual := StoredNative.operator_matrix (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
    (directed role within backwards body) store (fun _ => separate) environment
  exact actual.trans (congrArg actualWord
    (whole_directed_source_word role within backwards
      (Runtime.modulusInputs refs.input) body store))

/-- Normal's forward source operator is the exact original complete native placement. -/
lemma whole_normal_source_matrix
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (separate : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    sourceOperator (services := services) .normal within sameWires refs scratch false body
        store environment =
      (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires
        (bankCore within (normalCoreAt width (ControlledSourceWord.program width
          (StoredNative.word (Runtime.modulusInputs refs.input) body store))))).matrix
        environment := by
  have selected := whole_source_operator_word (services := services) .normal within sameWires
    refs scratch false body store separate environment
  change _ = (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
    (Runtime.bankWord within
      (StoredNative.word (Runtime.modulusInputs refs.input) body store))).matrix environment
    at selected
  rw [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix] at selected
  rw [unitaryOfEqualWires_matrix]
  exact selected.trans (reindex_equal
    (source := (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register)
    (target := ctx.register)
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires)
    (normal_bankWord_matrix within
      (StoredNative.word (Runtime.modulusInputs refs.input) body store) environment))

/-- Genuine Reuse is applied before capacity and full-bank placement for every source word. -/
lemma whole_reuse_source_matrix
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (separate : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    sourceOperator (services := services) .reuse within sameWires refs scratch false body
        store environment =
      (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
        ctx.quantumLayout sameWires
        (bankCore within ((ControlledResidentReuse.layout width).place
          (normalCoreAt width (ControlledSourceWord.program width
            (StoredNative.word (Runtime.modulusInputs refs.input) body store)))))).matrix
        environment := by
  have selected := whole_source_operator_word (services := services) .reuse within sameWires
    refs scratch false body store separate environment
  change _ = (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
    (Reuse.bankWord within
      (StoredNative.word (Runtime.modulusInputs refs.input) body store))).matrix environment
    at selected
  rw [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix] at selected
  rw [unitaryOfEqualWires_matrix]
  exact selected.trans (reindex_equal
    (source := (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.register)
    (target := ctx.register)
    (basisOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires)
    (reuse_bankWord_matrix within
      (StoredNative.word (Runtime.modulusInputs refs.input) body store) environment))

/-- Fresh backward records have the adjoint native operator at the same incoming source Store.

This does not adjoint a hybrid circuit, reverse a classical path or discard any
copy/clear result. Whole-program composition still has to transport the actual
source values through all preceding real returned Stores.
-/
lemma whole_backward_source_matrix
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (separate : scratch.key ∉ refs.input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    sourceOperator (services := services) role within sameWires refs scratch true body
        store environment =
      star (sourceOperator (services := services) role within sameWires refs scratch false body
        store environment) := by
  let gates := sourceRoleWord role within
    (StoredNative.word (Runtime.modulusInputs refs.input) body store)
  have forward := whole_source_operator_word (services := services) role within sameWires
    refs scratch false body store separate environment
  have backward := whole_source_operator_word (services := services) role within sameWires
    refs scratch true body store separate environment
  have reversed :
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates.reverse).matrix
        environment =
      star ((StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix
        environment) := by
    simp only [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix]
    rw [programList_reverse_matrix (Runtime.bank_encoding_total w)]
    exact UnitaryOperator.unitaryOperator_reindex_star _ _
  exact backward.trans (reversed.trans (congrArg star forward.symm))

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
