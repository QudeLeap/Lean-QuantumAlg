/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Coverage
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic

/-! # The original result positions partition exactly once by their actual output cells -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}
  (output : Fin width → CWriteRef ctx (.finite 2))

private def resultIndicesInGroup (key : StorageKey) : List (Fin width) :=
  (resultCellIndices output key).attach.toList.map Subtype.val

private lemma mem_resultIndicesInGroup (key : StorageKey) (index : Fin width) :
    index ∈ resultIndicesInGroup output key ↔ index ∈ resultCellIndices output key := by
  change _ ∈ ((resultCellIndices output key).attach.toList.map Subtype.val) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨owned, _, rfl⟩
    exact owned.property
  · intro member
    exact ⟨⟨index, member⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩

private lemma resultIndicesInGroup_nodup (key : StorageKey) :
    (resultIndicesInGroup output key).Nodup :=
  (Finset.nodup_toList _).map Subtype.val_injective

private lemma resultCellGroups_disjointLists
    (first second : {key // key ∈ resultCellKeys output}) (different : first ≠ second) :
    List.Disjoint (resultIndicesInGroup output first.val)
      (resultIndicesInGroup output second.val) := by
  apply List.disjoint_left.mpr
  intro index inFirst inSecond
  have distinct : first.val ≠ second.val := fun same => different (Subtype.ext same)
  exact Finset.disjoint_left.mp (resultCellIndices_disjoint output distinct)
    ((mem_resultIndicesInGroup output first.val index).mp inFirst)
    ((mem_resultIndicesInGroup output second.val index).mp inSecond)

/-- Flattening the genuine shared-cell groups lists every original result bit exactly once. -/
lemma resultCellGroupIndices_perm :
    ((resultCellGroupKeys output).flatMap fun key =>
      resultIndicesInGroup output key.val).Perm (List.finRange width) := by
  have unique :
      ((resultCellGroupKeys output).flatMap fun key =>
        resultIndicesInGroup output key.val).Nodup := by
    apply List.nodup_flatMap.mpr
    exact ⟨fun key _ => resultIndicesInGroup_nodup output key.val,
      (resultCellGroupKeys_nodup output).imp
      (fun {first second} different =>
        resultCellGroups_disjointLists output first second different)⟩
  apply (List.perm_ext_iff_of_nodup unique (List.nodup_finRange width)).mpr
  intro index
  constructor
  · intro _
    exact List.mem_finRange index
  · intro _
    let address := (output index).key
    have original : address ∈ resultCellKeys output := by
      have inImage (decision : DecidableEq StorageKey) :
          address ∈ @Finset.image (Fin width) StorageKey decision
            (fun position => (output position).key) Finset.univ := by
        let localDecision := decision
        exact Finset.mem_image_of_mem _ (Finset.mem_univ index)
      unfold resultCellKeys
      exact inImage _
    let key : {key // key ∈ resultCellKeys output} := ⟨address, original⟩
    have member : key ∈ resultCellGroupKeys output := by
      rw [resultCellGroupKeys, Finset.mem_toList]
      exact Finset.mem_attach _ _
    exact List.mem_flatMap.mpr ⟨key, member, (mem_resultIndicesInGroup output key.val index).mpr
      ((mem_resultCellIndices output key.val index).mpr rfl)⟩

end

end QuantumAlg.EncodedBit.WindowLookup
