/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Output.Semantics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Fold.Ports

/-!
# Exact selected output words on the complete original bank

The output orientation is applied to the whole Work2 before external control,
role placement and capacity injection. A fresh backward call reverses that
fully placed selected word. No classical value constructs executable syntax.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.OutputCode

noncomputable section

open Execution EncodedBit GateSpec FoldPorts ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

private lemma sourceWord_append (width : Nat)
    (first second : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    sourceWord width (first ++ second) = sourceWord width first ++ sourceWord width second := by
  exact (congrArg (List.map (OutputOrientation.placement width).placeGate)
    (FoldPlacement.focus_append width first second)).trans List.map_append

/-- The complete physical output placement keeps both original instruction lists in order. -/
lemma output_word_append {w width : Nat} (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (first second : List (GateSpec (MAU.Addition.Gidney.encoding (width + 3)))) :
    word role within (first ++ second) = word role within first ++ word role within second := by
  cases role with
  | normal =>
      exact (congrArg (Runtime.bankWord within) (sourceWord_append width first second)).trans
        (Runtime.bankWord_append within _ _)
  | reuse =>
      exact (congrArg (Reuse.bankWord within) (sourceWord_append width first second)).trans
        (Reuse.bankWord_append within _ _)

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (refs : Constants.Refs ctx (w + 1))

/-- The actual fixed source reads select the complete placed word before any reverse. -/
lemma output_directed_native_word (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) :
    StoredNative.word (FoldHalf.inputs (readWord refs.plus))
        (chunks role within backwards body) store =
      if backwards then
        (word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
          body store)).reverse
      else word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
        body store) := by
  have selected :
      StoredNative.word (FoldHalf.inputs (readWord refs.plus))
        (transform (word role within) body) store =
      word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus)) body store) := by
    apply word_transform _ _ (output_word_append role within)
    cases role <;> rfl
  cases backwards with
  | false => exact selected
  | true =>
      exact (StoredNative.word_reverse (FoldHalf.inputs (readWord refs.plus))
        (transform (word role within) body) store).trans
          (congrArg (List.reverse : List (GateSpec (RuntimeBank.prefixEncoding w)) → _) selected)

variable
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (scratch : CWriteRef ctx .bit)

/-- Every actual paid output branch has the exact phase of its complete selected native word. -/
lemma output_native_operator_word (backwards : Bool)
    (body : List (StoredNative.Chunk (MAU.Addition.Gidney.encoding (width + 3)) ((w + 1) + 3)))
    (store : Store ctx) (separate : scratch.key ∉ (readWord refs.plus).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    nativeOperator (services := services) role within sameWires refs scratch backwards body
        store environment =
      (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires
        (if backwards then
          (word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
            body store)).reverse
        else word role within (StoredNative.word (FoldHalf.inputs (readWord refs.plus))
          body store))).matrix environment := by
  let physical : List (GateSpec (RuntimeBank.prefixEncoding w)) →
      UnitaryOperator ctx.register := fun gates =>
    (StoredWordInput.nativeAt (QubitLayout.canonical _) sameWires gates).matrix environment
  have actual := StoredNative.operator_matrix (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (FoldHalf.inputs (readWord refs.plus)) scratch
    (chunks role within backwards body) store (fun _ => separate) environment
  exact actual.trans (congrArg physical
    (output_directed_native_word role within refs backwards body store))

end

end Inversion.Runtime.OutputCode

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
