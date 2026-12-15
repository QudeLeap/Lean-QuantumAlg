/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source

/-!
# Original main, length and complete output words from actual source reads

The native output includes the actual Work2 SWAP list before the full terminal
Work1 XOR. Its original modulus is read at this stage's incoming Store. Reverse
selection happens after complete role placement and retains the real source
read schedule. These are word equalities, without a reachable-state premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA

/-- The real width-only length writer has no optional source selector. -/
lemma whole_length_source_word {w width : Nat} (role : FoldPlacement.Role)
    (within : width ≤ w + 1) {ctx : RuntimeCtx .quantum}
    (inputs : Fin (w + 1) → CInputRef ctx .bit) (store : Store ctx) :
    StoredNative.word inputs
        (placed role within [⟨none, InitialLengthWrite.gates width⟩]) store =
      sourceRoleWord role within (InitialLengthWrite.gates width) := by
  rw [whole_placed_source_word]
  simp only [StoredNative.word, StoredNative.selected, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- The selected output word includes the actual complete SWAP before the terminal XOR. -/
lemma unload_source_word (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    {ctx : RuntimeCtx .quantum} (inputs : Fin capacity → CInputRef ctx .bit)
    (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs (UnloadSource.outputChunks within) store =
      OutputPortProgram.gates modulus := by
  rw [UnloadSource.outputChunks, StoredNative.word_append,
    UnloadSource.word_original modulus capacity within inputs store reads]
  simp only [StoredNative.word, StoredNative.selected, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, OutputPortProgram.gates]

/-- Actual incoming original-p reads select the whole original terminal native word. -/
lemma whole_unload_source_word (modulus w : Nat) (role : FoldPlacement.Role)
    (within : modulus.size ≤ w + 1) {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.unsignedWord (w + 1))) (store : Store ctx)
    (actual : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input)
        (placed role within (UnloadSource.outputChunks within)) store =
      sourceRoleWord role within (OutputPortProgram.gates modulus) := by
  have source := unload_source_word modulus (w + 1) within
    (Runtime.modulusInputs input) store (fun index =>
      (Runtime.modulusInputs_read input store index).trans
        (congrArg (fun value : Nat => value.testBit index.val) actual))
  exact (whole_placed_source_word role within (Runtime.modulusInputs input)
    (UnloadSource.outputChunks within) store).trans
      (congrArg (sourceRoleWord role within) source)

/-- The forward and freshly read reverse length words use the same complete physical role. -/
lemma whole_directed_length_word {w width : Nat} (role : FoldPlacement.Role)
    (within : width ≤ w + 1) (backwards : Bool) {ctx : RuntimeCtx .quantum}
    (inputs : Fin (w + 1) → CInputRef ctx .bit) (store : Store ctx) :
    StoredNative.word inputs
        (directed role within backwards [⟨none, InitialLengthWrite.gates width⟩]) store =
      if backwards then (sourceRoleWord role within (InitialLengthWrite.gates width)).reverse
      else sourceRoleWord role within (InitialLengthWrite.gates width) := by
  rw [whole_directed_source_word]
  simp only [StoredNative.word, StoredNative.selected, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]

/-- Fresh backward main-load reads select the reverse of the full original physical word. -/
lemma whole_directed_main_word (modulus w : Nat) (role : FoldPlacement.Role)
    (within : modulus.size ≤ w + 1) (backwards : Bool) {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.unsignedWord (w + 1))) (store : Store ctx)
    (actual : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input)
        (directed role within backwards (Runtime.sourceLoadChunks within)) store =
      if backwards then
        (sourceRoleWord role within
          (Work1Constant.gates modulus.size
            (BitVec.equivFin (InitialPortProgram.mask modulus)))).reverse
      else sourceRoleWord role within
        (Work1Constant.gates modulus.size
          (BitVec.equivFin (InitialPortProgram.mask modulus))) := by
  cases backwards with
  | false => exact whole_main_source_word modulus w role within input store actual
  | true =>
      exact (StoredNative.word_reverse (Runtime.modulusInputs input)
        (placed role within (Runtime.sourceLoadChunks within)) store).trans
          (congrArg List.reverse
            (whole_main_source_word modulus w role within input store actual))

/-- The freshly read backward output reverses SWAP and XOR in their exact original order. -/
lemma whole_directed_unload_word (modulus w : Nat) (role : FoldPlacement.Role)
    (within : modulus.size ≤ w + 1) (backwards : Bool) {ctx : RuntimeCtx .quantum}
    (input : CInputRef ctx (.unsignedWord (w + 1))) (store : Store ctx)
    (actual : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input)
        (directed role within backwards (UnloadSource.outputChunks within)) store =
      if backwards then
        (sourceRoleWord role within (OutputPortProgram.gates modulus)).reverse
      else sourceRoleWord role within (OutputPortProgram.gates modulus) := by
  cases backwards with
  | false => exact whole_unload_source_word modulus w role within input store actual
  | true =>
      exact (StoredNative.word_reverse (Runtime.modulusInputs input)
        (placed role within (UnloadSource.outputChunks within)) store).trans
          (congrArg List.reverse
            (whole_unload_source_word modulus w role within input store actual))

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
