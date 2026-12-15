/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Syntax

/-! # Typed selected-word concatenation with one actual unconditional native chunk -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The last unselected chunk contributes exactly its already supplied native gates. -/
lemma stored_native_word_append_none {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} {ctx : RuntimeCtx .quantum} (inputs : Fin count → CInputRef ctx .bit)
    (body : List (Chunk encoding count)) (store : Store ctx) (last : List (GateSpec encoding)) :
    word inputs (body ++ [⟨none, last⟩]) store = word inputs body store ++ last := by
  let suffix : List (Chunk encoding count) := [⟨none, last⟩]
  have split : word inputs (body ++ suffix) store =
      word inputs body store ++ word inputs suffix store :=
    word_append (Data := Data) (encoding := encoding) (n := count) (ctx := ctx)
      inputs body suffix store
  have tail : word inputs suffix store = last := by
    change last ++ [] = last
    exact List.append_nil last
  exact split.trans (congrArg (fun gates : List (GateSpec encoding) =>
    word inputs body store ++ gates) tail)

/-- A proved original selected word is retained before the supplied unconditional native tail. -/
lemma stored_native_word_append_none_of {Data : Type} {encoding : BinaryLabelEncoding Data}
    {count : Nat} {ctx : RuntimeCtx .quantum} (inputs : Fin count → CInputRef ctx .bit)
    (body : List (Chunk encoding count)) (store : Store ctx)
    (first last : List (GateSpec encoding)) (actual : word inputs body store = first) :
    word inputs (body ++ [⟨none, last⟩]) store = first ++ last := by
  have split := @stored_native_word_append_none Data encoding count ctx inputs body store last
  exact split.trans (congrArg (fun gates : List (GateSpec encoding) => gates ++ last) actual)

end

end QuantumAlg.EncodedBit.StoredNative
