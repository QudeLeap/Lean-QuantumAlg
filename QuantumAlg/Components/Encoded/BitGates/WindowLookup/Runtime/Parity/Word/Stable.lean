/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Correctness
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Structural word and packed-mask reads survive writes to single bits

A projection may discard a bit in an unselected product component. Its structural key list
still mentions that bit, so separation of the entire list is stronger than the read law.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word

open Execution

noncomputable section

private def SameWords : (shape : CShape) → shape.Value → shape.Value → Prop
  | .bit, _, _ => True
  | .product left right, a, b =>
      SameWords left a.first b.first ∧ SameWords right a.second b.second
  | .fixedVector _ element, a, b => ∀ index, SameWords element (a.get index) (b.get index)
  | _, a, b => a = b

private lemma sameWords_refl (shape : CShape) (a : shape.Value) : SameWords shape a a := by
  induction shape with
  | product _ _ left right => exact ⟨left _, right _⟩
  | fixedVector _ _ element => exact fun _ => element _
  | bit => trivial
  | _ => rfl

variable {ctx : RuntimeCtx .quantum}

private lemma sameWords_write_bit {shape : CShape} (store : Store ctx)
    (ref : CWriteRef ctx .bit) (bit : CShape.Value .bit) (input : CInputRef ctx shape) :
    SameWords shape ((store.write ref bit).read input) (store.read input) := by
  induction input with
  | storage observed =>
    by_cases same : ref.key = observed.key
    · have shapes := CStorageRef.storageRef_shape_eq_of_key ref.toCStorageRef observed same
      cases shapes
      trivial
    · rw [Store.read_write_other _ _ _ _ same]
      exact sameWords_refl _ _
  | product _ _ left right => exact ⟨left, right⟩
  | fixedVector _ entries => exact entries
  | first _ original => exact original.1
  | second _ original => exact original.2
  | vectorGet _ index original => exact original index
  | bitsGet | wordBitGet => trivial

lemma read_word_write_bit {width : Nat} (store : Store ctx)
    (ref : CWriteRef ctx .bit) (bit : CShape.Value .bit)
    (input : CInputRef ctx (.unsignedWord width)) :
    (store.write ref bit).read input = store.read input :=
  sameWords_write_bit store ref bit input

lemma read_mask_write_bit {width : Nat} (store : Store ctx)
    (ref : CWriteRef ctx .bit) (bit : CShape.Value .bit)
    (input : CInputRef ctx (.bits width)) :
    (store.write ref bit).read input = store.read input :=
  sameWords_write_bit store ref bit input

/-- Both operands of a legacy parity contribution keep their actual values under bit writes. -/
def Stable (pair : CInputRef ctx .bit × CInputRef ctx .bit) : Prop :=
  ∀ (store : Store ctx) (ref : CWriteRef ctx .bit) (bit : CShape.Value .bit),
    (store.write ref bit).read pair.1 = store.read pair.1 ∧
    (store.write ref bit).read pair.2 = store.read pair.2

lemma inputs_stable {width : Nat} (table : CInputRef ctx (.unsignedWord width))
    (measured : CInputRef ctx (.bits width)) :
    ∀ pair ∈ inputs table measured, Stable pair := by
  intro pair member
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
  intro store ref bit
  exact ⟨congrArg (fun word => word.wordBitGet index.rev)
      (read_word_write_bit store ref bit table),
    congrArg (fun mask => mask.bitGet index) (read_mask_write_bit store ref bit measured)⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeParity.Word
