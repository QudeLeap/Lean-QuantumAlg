/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Core.Base.Accounting.Context.Embedding.Construction

/-! # Place both actual preparation banks and retain every original spectator entry -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Gate.ClassicalMask OrderPreparation.Runtime

noncomputable section

variable {left right caller : RuntimeCtx .quantum}
  (leftPresent : left.entries ⊆ caller.entries) (rightPresent : right.entries ⊆ caller.entries)
  (keySeparation : List.Disjoint left.keys right.keys)

include keySeparation in
private lemma pairSelected_keys :
    ((left.entries ++ right.entries).map RuntimeEntry.key).Nodup := by
  rw [List.map_append]
  exact left.keysNodup.append right.keysNodup keySeparation

include leftPresent rightPresent in
private lemma pairSelected_present :
    left.entries ++ right.entries ⊆ caller.entries := by
  intro entry member
  exact (List.mem_append.mp member).elim
    (fun present => leftPresent present) (fun present => rightPresent present)

local notation "spectators" => maskFrame caller (left.entries ++ right.entries)

include leftPresent rightPresent keySeparation in
private lemma pairComplete :
    (left.entries ++ right.entries ++ (spectators).entries).Perm caller.entries :=
  maskFrame_complete_entries caller (left.entries ++ right.entries)
    (pairSelected_keys keySeparation) (pairSelected_present leftPresent rightPresent)

include leftPresent rightPresent keySeparation in
private lemma pairWiresNodup :
    (left.physicalIdx ++ right.physicalIdx ++ (spectators).physicalIdx).Nodup := by
  have complete := pairComplete leftPresent rightPresent keySeparation
  have nodup := ((complete.flatMap_right RuntimeEntry.quantumWires).map
    QuantumWire.identity).nodup_iff.mpr caller.identitiesNodup
  simpa only [RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires, List.flatMap_append,
    List.map_append] using nodup

include leftPresent rightPresent keySeparation in
/-- Disjoint original keys in two actual slices imply disjoint physical identities. -/
lemma bankPairSeparate : RuntimeCtx.StorageDisjoint left right := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint left right).mpr
  exact ⟨keySeparation, List.disjoint_of_nodup_append
    (List.Nodup.of_append_left (pairWiresNodup leftPresent rightPresent keySeparation))⟩

local notation "both" =>
  left.disjointUnion right (bankPairSeparate leftPresent rightPresent keySeparation)

private lemma pairSpectatorsSeparate :
    RuntimeCtx.StorageDisjoint both spectators := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint both spectators).mpr
  rw [RuntimeCtx.keys_disjointUnion, RuntimeCtx.physicalIdx_disjointUnion]
  have complete := pairComplete leftPresent rightPresent keySeparation
  have keys := (complete.map RuntimeEntry.key).nodup_iff.mpr caller.keysNodup
  rw [List.map_append, List.map_append] at keys
  exact ⟨List.disjoint_of_nodup_append keys,
    List.disjoint_of_nodup_append (pairWiresNodup leftPresent rightPresent keySeparation)⟩

/-- Place the two real parallel children by their existing entries, keeping every spectator. -/
def bankPairEmbedding : ContextEmbedding both caller where
  keys := Function.Embedding.refl _
  physical := Function.Embedding.refl _
  frame := spectators
  separate := by
    rw [runtimeCtx_relabel_refl]
    exact pairSpectatorsSeparate leftPresent rightPresent keySeparation
  covers := by
    change (((both).relabel _ _).entries ++ (spectators).entries).Perm caller.entries
    rw [runtimeCtx_relabel_refl]
    exact pairComplete leftPresent rightPresent keySeparation

section AllocatedBanks

variable {width : Nat} (first second : OwnedBank caller)
    (leftCells rightCells : Cells caller (bankWorkShapes width))
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)
    (leftFits : width + 1 ≤ first.count) (rightFits : width + 1 ≤ second.count)
    (leftQubit : ∀ wire : Fin first.count, (first.layout.wire wire).dimension = 2)
    (rightQubit : ∀ wire : Fin second.count, (second.layout.wire wire).dimension = 2)

private abbrev leftContext := bankLocalContext first leftCells leftDistinct
private abbrev rightContext := bankLocalContext second rightCells rightDistinct

private lemma leftChild_present : (leftContext first leftCells leftDistinct).entries ⊆
    caller.entries :=
  bankLocalEntries_subset first leftCells

private lemma rightChild_present : (rightContext second rightCells rightDistinct).entries ⊆
    caller.entries :=
  bankLocalEntries_subset second rightCells

/-- The exact cell packages and owned slices determine the real parallel D2 placement. -/
def placePaidBanks
    (apart : List.Disjoint (leftContext first leftCells leftDistinct).keys
      (rightContext second rightCells rightDistinct).keys) :
    BankPlacement
      (bankPairSeparate (leftChild_present first leftCells leftDistinct)
        (rightChild_present second rightCells rightDistinct) apart)
      (bankInLocalContext first leftCells leftDistinct leftFits leftQubit)
      (bankInLocalContext second rightCells rightDistinct rightFits rightQubit) caller :=
  BankPlacement.atEmbedding (bankPairEmbedding (leftChild_present first leftCells leftDistinct)
    (rightChild_present second rightCells rightDistinct) apart)

end AllocatedBanks

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
