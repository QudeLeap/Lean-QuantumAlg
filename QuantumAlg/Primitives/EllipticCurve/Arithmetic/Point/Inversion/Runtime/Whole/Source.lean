/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Code

/-!
# Real original-p reads in the complete fixed whole-program source stages

These equalities interpret already fixed source instructions and whole-bank
physical placements. Nat p occurs only in mathematical conclusions. Actual
programs retain the original typed UInt C reference, the public finite arm
width and every paid scratch operation. The main load stays separate from
the later length write, and the actual native reverse follows full placement.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat}

/-- Static literal native words have exactly the same complete role placement as source chunks. -/
def sourceRoleWord (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (body : List (GateSpec (SharedEEA.encoding width))) :
    List (GateSpec (RuntimeBank.prefixEncoding w)) :=
  match role with
  | .normal => Runtime.bankWord within body
  | .reuse => Reuse.bankWord within body

/-- Actual stored source selection commutes with each genuine complete caller-role placement. -/
lemma whole_placed_source_word (role : FoldPlacement.Role) (within : width ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) :
    StoredNative.word inputs (placed role within body) store =
      sourceRoleWord role within (StoredNative.word inputs body store) := by
  cases role with
  | normal => exact Runtime.word_bankChunks within inputs body store
  | reuse => exact Reuse.word_placeChunks within inputs body store

private lemma reverse_same {Data : Type} (first second : List Data) (same : first = second) :
    first.reverse = second.reverse := by
  cases same
  rfl

/-- Fresh backward reads select the reverse only after the whole actual native placement. -/
lemma whole_directed_source_word (role : FoldPlacement.Role) (within : width ≤ w + 1)
    (backwards : Bool) {ctx : RuntimeCtx .quantum}
    (inputs : Fin (w + 1) → CInputRef ctx .bit)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) :
    StoredNative.word inputs (directed role within backwards body) store =
      if backwards then
        (sourceRoleWord role within (StoredNative.word inputs body store)).reverse
      else sourceRoleWord role within (StoredNative.word inputs body store) := by
  cases backwards with
  | false => exact whole_placed_source_word role within inputs body store
  | true =>
      exact (StoredNative.word_reverse inputs (placed role within body) store).trans
        (reverse_same _ _ (whole_placed_source_word role within inputs body store))

/-- The true original UInt C reads select the literal original main mask at the selected width.
The later length writer is absent from this main-load word. -/
lemma whole_main_source_word (modulus w : Nat) (role : FoldPlacement.Role)
    (within : modulus.size ≤ w + 1) {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.unsignedWord (w + 1))) (store : Store ctx)
    (actual : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input)
        (placed role within (Runtime.sourceLoadChunks within)) store =
      sourceRoleWord role within
        (Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus))) := by
  have source : StoredNative.word (Runtime.modulusInputs input)
      (Runtime.sourceLoadChunks within) store =
        Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) :=
    Runtime.sourceLoad_word modulus (w + 1) within (Runtime.modulusInputs input) store
      (fun index => (Runtime.modulusInputs_read input store index).trans
        (congrArg (fun value : Nat => value.testBit index.val) actual))
  let physical : List (GateSpec (SharedEEA.encoding modulus.size)) →
      List (GateSpec (RuntimeBank.prefixEncoding w)) := sourceRoleWord role within
  exact (whole_placed_source_word role within (Runtime.modulusInputs input)
    (Runtime.sourceLoadChunks within) store).trans (congrArg physical source)

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Every actual source stage preserves the original p read under the real scratch separation. -/
lemma whole_source_record_input (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (store : Store ctx) (separate : scratch.key ∉ refs.input.storageKeys) :
    (StoredNative.record (allowAllocation := false) (services := services)
      (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
      (directed role within backwards body) store).1.read refs.input =
        store.read refs.input :=
  StoredNative.record_other (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (Runtime.modulusInputs refs.input) scratch _ store refs.input separate

/-- Complete CQ semantics of the genuine paid source stages keeps every old and new record. -/
lemma whole_source_code_execute (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (sourceCode (services := services) role within sameWires refs scratch backwards body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (StoredNative.operator (allowAllocation := false) (services := services)
          (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
          (directed role within backwards body) entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let actual := StoredNative.record (allowAllocation := false) (services := services)
            (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
            (directed role within backwards body) entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  StoredNative.code_execute (allowAllocation := false) (QubitLayout.canonical _) sameWires
    (Runtime.modulusInputs refs.input) scratch _ environment Reference state

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
