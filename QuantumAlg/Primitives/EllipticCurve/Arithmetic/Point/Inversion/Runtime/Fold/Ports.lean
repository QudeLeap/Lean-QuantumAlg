/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Syntax

/-!
# Static fixed/source ports for literal existing HRS stored native words

A constant position may be a genuine structural source index or a public
fixed bit such as the comparison's extra zero high bit. Remapping changes
only static selectors and never takes a Store to construct executable code.
The Boolean-word functions below interpret the fixed syntax for proofs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.FoldPorts

noncomputable section

open Execution EncodedBit

/-- An intrinsic native constant position names a public fixed bit or an actual paid source bit. -/
inductive Port (count : Nat) where
  | fixed (value : Bool)
  | source (index : Fin count)

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {count sourceCount : Nat}

/-- This transformation depends only on already stored selectors and public static ports. -/
def remapChunk (ports : Fin count → Port sourceCount)
    (chunk : StoredNative.Chunk encoding count) : StoredNative.Chunk encoding sourceCount :=
  match chunk.selector with
  | none => ⟨none, chunk.gates⟩
  | some index =>
      match ports index with
      | .fixed false => ⟨none, []⟩
      | .fixed true => ⟨none, chunk.gates⟩
      | .source position => ⟨some position, chunk.gates⟩

/-- Keep the exact original chronological list of native chunks. -/
def remap (ports : Fin count → Port sourceCount)
    (chunks : List (StoredNative.Chunk encoding count)) :
    List (StoredNative.Chunk encoding sourceCount) :=
  chunks.map (remapChunk ports)

variable {ctx : RuntimeCtx .quantum} (inputs : Fin sourceCount → CInputRef ctx .bit)

/-- Mathematical interpretation of a static port, never an instruction-construction callback. -/
def portValue (store : Store ctx) : Port sourceCount → Bool
  | .fixed value => value
  | .source position => (store.read (inputs position)).toBool

/-- Pure interpretation of existing chunks under a supplied bit valuation. -/
def interpretedWord (values : Fin count → Bool)
    (chunks : List (StoredNative.Chunk encoding count)) : List (GateSpec encoding) :=
  chunks.flatMap fun chunk => match chunk.selector with
    | none => chunk.gates
    | some index => if values index then chunk.gates else []

/-- The actual paid source schedule selects precisely the corresponding literal original word. -/
lemma remap_word (ports : Fin count → Port sourceCount)
    (chunks : List (StoredNative.Chunk encoding count)) (store : Store ctx) :
    StoredNative.word inputs (remap ports chunks) store =
      interpretedWord (fun index => portValue inputs store (ports index)) chunks := by
  unfold StoredNative.word remap interpretedWord
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro chunk _present
  rcases chunk with ⟨selector, gates⟩
  cases selector with
  | none => rfl
  | some index =>
      cases selected : ports index with
      | fixed value =>
          cases value <;> simp [remapChunk, StoredNative.selected, selected, portValue]
      | source position => simp [remapChunk, StoredNative.selected, selected, portValue]

/-- Port remapping retains every original position, including known-zero empty native arms. -/
lemma remap_length (ports : Fin count → Port sourceCount)
    (chunks : List (StoredNative.Chunk encoding count)) :
    (remap ports chunks).length = chunks.length := by
  simp only [remap, List.length_map]

/-- The mathematical valuation is used only to relate already fixed native gate words. -/
lemma interpretedWord_append (values : Fin count → Bool)
    (first second : List (StoredNative.Chunk encoding count)) :
    interpretedWord values (first ++ second) =
      interpretedWord values first ++ interpretedWord values second :=
  List.flatMap_append

/-- Apply a fixed original native-list placement to each already stored chunk. -/
def transform {Target : Type} {target : BinaryLabelEncoding Target}
    (native : List (GateSpec encoding) → List (GateSpec target))
    (chunks : List (StoredNative.Chunk encoding count)) :
    List (StoredNative.Chunk target count) :=
  chunks.map fun chunk => ⟨chunk.selector, native chunk.gates⟩

/-- Literal-word interpretation commutes with any fixed append-preserving native placement. -/
lemma interpretedWord_transform {Target : Type} {target : BinaryLabelEncoding Target}
    (native : List (GateSpec encoding) → List (GateSpec target))
    (empty : native [] = [])
    (append : ∀ first second, native (first ++ second) = native first ++ native second)
    (values : Fin count → Bool) (chunks : List (StoredNative.Chunk encoding count)) :
    interpretedWord values (transform native chunks) = native (interpretedWord values chunks) := by
  induction chunks with
  | nil => exact empty.symm
  | cons chunk rest ih =>
      simp only [transform, List.map_cons, interpretedWord, List.flatMap_cons] at ih ⊢
      rw [ih, append]
      congr 1
      cases selector : chunk.selector with
      | none => rfl
      | some index =>
          cases value : values index with
          | false => simpa only [value, Bool.false_eq_true, ↓reduceIte] using empty.symm
          | true => simp only [value, ↓reduceIte]

/-- The same law applies to actual original structural Store reads, without constructing code. -/
lemma word_transform {Target : Type} {target : BinaryLabelEncoding Target}
    (native : List (GateSpec encoding) → List (GateSpec target))
    (empty : native [] = [])
    (append : ∀ first second, native (first ++ second) = native first ++ native second)
    (sourceInputs : Fin count → CInputRef ctx .bit)
    (chunks : List (StoredNative.Chunk encoding count)) (store : Store ctx) :
    StoredNative.word sourceInputs (transform native chunks) store =
      native (StoredNative.word sourceInputs chunks store) := by
  change interpretedWord (fun index => (store.read (sourceInputs index)).toBool)
    (transform native chunks) =
      native (interpretedWord (fun index => (store.read (sourceInputs index)).toBool) chunks)
  exact interpretedWord_transform native empty append _ chunks

/-- A fixed placement keeps every optional copy and both clears in its original slot. -/
lemma transform_optionalCount {Target : Type} {target : BinaryLabelEncoding Target}
    (native : List (GateSpec encoding) → List (GateSpec target))
    (chunks : List (StoredNative.Chunk encoding count)) :
    StoredNative.optionalCount (transform native chunks) = StoredNative.optionalCount chunks := by
  simp only [StoredNative.optionalCount, transform, List.filter_map, List.length_map,
    Function.comp_def]

/-- Reverse the expanded native instructions and the original chunk chronology. -/
lemma interpretedWord_reverse (values : Fin count → Bool)
    (chunks : List (StoredNative.Chunk encoding count)) :
    interpretedWord values (StoredNative.reverseChunks chunks) =
      (interpretedWord values chunks).reverse := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
      simp only [StoredNative.reverseChunks, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, interpretedWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.reverse_append] at ih ⊢
      rw [ih]
      cases selector : chunk.selector with
      | none => rfl
      | some index => cases value : values index <;> simp [value]

end

end Inversion.Runtime.FoldPorts

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
