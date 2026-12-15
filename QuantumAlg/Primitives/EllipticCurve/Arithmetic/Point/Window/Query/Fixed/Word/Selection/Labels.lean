/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Word.Selection.Events

/-! # Individual operations in the fixed-width parity inventory -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

private abbrev Closed := Model (services := .empty)

/-- Literal operations of a repeated two-instruction block. -/
private lemma replicate_pair (x y : Resource.Event Closed) (n : Nat) :
    ResourcePool.ofList (List.replicate n [x, y]).flatten =
      n • (ResourcePool.singleton x + ResourcePool.singleton y) := by
  induction n with
  | zero => simp [ResourcePool.ofList_nil]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ResourcePool.ofList_append, ih, succ_nsmul,
      ResourcePool.ofList_cons, ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero,
      add_comm]

private def op (label : Resource.ClassicalOpLabel) : ResourcePool Closed :=
  ResourcePool.singleton (.classicalOperation label)

def bitLabels (width : Nat) : ResourcePool Closed :=
  op (.bit .xor) + width • (op (.bit .and) + op (.bit .xor))

def wordLabels (extra : Nat) : ResourcePool Closed :=
  let width := extra + 3
  (op (.wordBinary .bitAnd width) +
    (op (.wordUnary .shiftRight width) + op (.wordBinary .bitXor width)) +
      passes extra • (op (.wordBinary .quotient width) + op (.wordBinary .bitXor width))) +
    (op (.bit .copy) + op (.bit .xor))

lemma parity_labels (width : Nat) : RuntimeRow.parityEnvelope .empty width = bitLabels width := by
  rw [RuntimeRow.parityEnvelope, ResourcePool.ofList_cons, replicate_pair]
  rfl

lemma folded_labels (extra : Nat) :
    ResourcePool.ofList (Registers.events (oracles := .empty) (services := .empty) extra) =
      wordLabels extra := by
  unfold Registers.events Registers.stageEvents
  simp only [ResourcePool.ofList_append, replicate_pair, ResourcePool.ofList_cons,
    ResourcePool.ofList_nil, add_zero]
  rfl

private lemma seed_labels {extra : Nat} (indices : List (Fin (passes extra))) :
    ResourcePool.ofList (Workspace.seedTrace .empty indices) =
      indices.length • (op (.wordBinary .bitXor (extra + 3)) +
        op (.wordUnary .increment (extra + 3))) +
      (indices.map Registers.distance).sum • op (.wordUnary .shiftLeft (extra + 3)) := by
  induction indices with
  | nil => simp only [List.length_nil, List.map_nil, List.sum_nil, zero_smul,
      add_zero, Workspace.seedTrace, List.flatMap_nil, ResourcePool.ofList_nil]
  | cons index rest ih =>
    change ResourcePool.ofList
      (ClassicalRoutines.Word.PowerOfTwo.powerTrace (model := Closed) (extra + 3)
        (Registers.distance index) ++ Workspace.seedTrace .empty rest) = _
    rw [ResourcePool.ofList_append, ih, List.length_cons, succ_nsmul, List.map_cons, List.sum_cons,
      add_smul, ClassicalRoutines.Word.PowerOfTwo.powerTrace,
      ClassicalRoutines.Word.PowerOfTwo.shiftTrace, ResourcePool.ofList_append,
      ResourcePool.ofList_replicate, ResourcePool.ofList_cons, ResourcePool.ofList_cons,
      ResourcePool.ofList_nil, add_zero]
    unfold op ResourcePool.scale
    ac_rfl

def prepareLabels (extra : Nat) : ResourcePool Closed :=
  let width := extra + 3
  width • (op (.wordUnary .shiftLeft width) + op (.wordUnary .increment width)) +
    (passes extra • (op (.wordBinary .bitXor width) + op (.wordUnary .increment width)) +
      (2 ^ (passes extra + 1) - 2) • op (.wordUnary .shiftLeft width))

lemma preparation_labels (extra : Nat) :
    WordPhase.preparationPool extra .empty = prepareLabels extra := by
  unfold WordPhase.preparationPool
  rw [seed_labels, List.length_finRange]
  have eq := Workspace.distance_sum (passes extra)
  rw [show ((List.finRange (passes extra)).map Registers.distance).sum =
    2 ^ (passes extra + 1) - 2 by omega]
  rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion.Word
