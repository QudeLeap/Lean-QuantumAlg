/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load.Source
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Word

/-!
# Original modulus selected words and the genuine static length tail

Actual structural UIntC reads interpret the stored main mask. The native
length word is the same fixed intrinsic-width tail. This proof owner introduces
no circuits or source-load constructors; bank placement is proved by callers.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.SourceWord

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec
open MAU.Inversion MAU.Inversion.SharedEEA
open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
open Inversion

private lemma source_with_length_word (modulus capacity : Nat)
    (within : modulus.size ≤ capacity) {ctx : RuntimeCtx .quantum}
    (inputs : Fin capacity → CInputRef ctx .bit) (store : Store ctx)
    (reads : ∀ index, (store.read (inputs index)).toBool = modulus.testBit index.val) :
    StoredNative.word inputs
      (Runtime.sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates modulus.size⟩]) store =
        Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size :=
  StoredNative.stored_native_word_append_none_of inputs (Runtime.sourceLoadChunks within) store
    _ (InitialLengthWrite.gates modulus.size)
    (Runtime.sourceLoad_word modulus capacity within inputs store reads)

/-- Actual original UIntC reads determine the original main mask followed by its length word. -/
lemma stored_modulus_main_length_word (modulus w : Nat) (within : modulus.size ≤ w + 1)
    {ctx : RuntimeCtx .quantum} (input : CInputRef ctx (.unsignedWord (w + 1)))
    (store : Store ctx) (read : (store.read input).toNat = modulus) :
    StoredNative.word (Runtime.modulusInputs input)
      (Runtime.sourceLoadChunks within ++ [⟨none, InitialLengthWrite.gates modulus.size⟩]) store =
        Work1Constant.gates modulus.size (BitVec.equivFin (InitialPortProgram.mask modulus)) ++
          InitialLengthWrite.gates modulus.size := by
  exact source_with_length_word modulus (w + 1) within (Runtime.modulusInputs input) store
    (fun index => (Runtime.modulusInputs_read input store index).trans
      (congrArg (fun value : Nat => value.testBit index.val) read))

end

end Inversion.Runtime.SourceWord

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
