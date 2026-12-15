/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics

/-! # Fixed stored native chunks, selected words, literal expanded reverse and all-arm size -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- One statically supplied native word, optionally selected by one structural source position. -/
structure Chunk {Data : Type} (encoding : BinaryLabelEncoding Data) (n : Nat) where
  selector : Option (Fin n)
  gates : List (GateSpec encoding)

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

/-- Mathematical selected word; this function is not an executable circuit callback. -/
def selected (chunk : Chunk encoding n) (store : Store ctx) : List (GateSpec encoding) :=
  match chunk.selector with
  | none => chunk.gates
  | some index => if (store.read (inputs index)).toBool then chunk.gates else []

/-- Mathematical ordered concatenation of the original complete selected native words. -/
def word (chunks : List (Chunk encoding n)) (store : Store ctx) : List (GateSpec encoding) :=
  chunks.flatMap fun chunk => selected inputs chunk store

/-- Reverse expanded native chunks and their chronological positions, retaining paid reads. -/
def reverseChunks (chunks : List (Chunk encoding n)) : List (Chunk encoding n) :=
  chunks.reverse.map fun chunk => {chunk with gates := chunk.gates.reverse}

/-- The reverse schedule realizes the literal reversed fully expanded native word. -/
lemma word_reverse (chunks : List (Chunk encoding n)) (store : Store ctx) :
    word inputs (reverseChunks chunks) store = (word inputs chunks store).reverse := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      simp only [reverseChunks, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, word, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.reverse_append] at ih ⊢
      rw [ih]
      cases selector : chunk.selector with
      | none => simp [selected, selector]
      | some index =>
          cases sourceBit : (store.read (inputs index)).toBool <;>
            simp [selected, selector, sourceBit]

/-- Exact count of optional nodes, independent of the stored value. -/
def optionalCount (chunks : List (Chunk encoding n)) : Nat :=
  (chunks.filter fun chunk => chunk.selector.isSome).length

/-- Concatenation of static chunks is ordinary ordered concatenation of native words. -/
lemma word_append {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
    (inputs : Fin n → CInputRef ctx .bit) (first second : List (Chunk encoding n))
    (store : Store ctx) :
    word inputs (first ++ second) store = word inputs first store ++
      word inputs second store :=
  List.flatMap_append

/-- Reversing expanded words neither adds nor removes optional paid source reads. -/
lemma optionalCount_reverse {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
    (chunks : List (Chunk encoding n)) :
    optionalCount (reverseChunks chunks) = optionalCount chunks := by
  simp only [optionalCount, reverseChunks, List.filter_map, List.length_map,
    List.filter_reverse, List.length_reverse, Function.comp_def]

/-- Count every gate stored in every optional arm, independently of the selected source value. -/
def staticNativeSlots {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
    (chunks : List (Chunk encoding n)) : Nat :=
  (chunks.map fun chunk => chunk.gates.length).sum

/-- Reversing fully expanded chunks preserves their complete stored native size. -/
lemma staticNativeSlots_reverse {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
    (chunks : List (Chunk encoding n)) :
    staticNativeSlots (reverseChunks chunks) = staticNativeSlots chunks := by
  simp [staticNativeSlots, reverseChunks, List.map_reverse, List.sum_reverse, Function.comp_def]

end

end QuantumAlg.EncodedBit.StoredNative
