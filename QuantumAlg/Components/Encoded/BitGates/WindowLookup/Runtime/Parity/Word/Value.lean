/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Fold
import all QuantumAlg.Components.Classical.TerminalDecode.FoldSemantics

/-! # Agreement with the original measured-position dot product -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word

open Execution ClassicalAlgorithms.TerminalDecode ClassicalRoutines.TerminalDecode

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Interpret exactly the low-to-high positions used by the original bit traversal. -/
def maskValue (measured : CInputRef ctx (.bits width)) (store : Store ctx) : Nat :=
  Nat.ofBits (fun bit => (store.read (.bitsGet measured bit)).toBool)

lemma maskValue_bit (measured : CInputRef ctx (.bits width)) (store : Store ctx)
    (index : Fin width) :
    (maskValue measured store).testBit index.val =
      (store.read (.bitsGet measured index)).toBool :=
  Nat.testBit_ofBits_lt (fun bit => (store.read (.bitsGet measured bit)).toBool)
    index.val index.isLt

/-- The paid little-endian decoder materializes precisely the mask used in the dot product. -/
lemma decode_mask {model : ExecutionModel} [BitWord.Selected model]
    {caller : RuntimeCtx model.kind} (measured : CInputRef caller (.bits width))
    (output : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    (separate : output.key ∉ measured.storageKeys) :
    ((foldStep (model := model) output
      (List.ofFn (fun i => CInputRef.bitsGet measured (sourceIndex .littleEndian i)))
      store).1.read (writeInput output)).toNat =
        Nat.ofBits (fun bit => (store.read (.bitsGet measured bit)).toBool) :=
  terminalDecode_intoFromBitRefs_read_output (model := model) .littleEndian
    (fun bit => .bitsGet measured bit) output store (fun _ => separate)

/-- AND of equal-index words computes exactly the former bit-pair fold. -/
lemma and_value (table : CInputRef ctx (.unsignedWord width))
    (measured : CInputRef ctx (.bits width)) (store : Store ctx) :
    (List.range width).foldr
      (fun i t => ((store.read table).toNat &&& maskValue measured store).testBit i ^^ t)
      false = value (inputs table measured) store := by
  rw [← List.map_coe_finRange_eq_range, List.foldr_map, inputs, List.ofFn_eq_map, value,
    List.foldr_map]
  simp only [Nat.testBit_and, maskValue_bit, wordBit_read]

lemma foldWord_value {extra : Nat} (table : CInputRef ctx (.unsignedWord (extra + 3)))
    (measured : CInputRef ctx (.bits (extra + 3))) (store : Store ctx) :
    let reduced := foldWord ((store.read table).toNat &&& maskValue measured store)
      (rounds (extra + 3))
    (reduced.testBit 0 ^^ reduced.testBit (2 ^ rounds (extra + 3))) =
      value (inputs table measured) store :=
  (padded_parity (Nat.lt_of_le_of_lt Nat.and_le_left
    (store.read table).toNat_lt)).trans (and_value table measured store)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word
