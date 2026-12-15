/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Disjoint
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Nodup

/-! # Exact partition of the correction groups and the original spectator frame -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width)
  (output : Fin width → CWriteRef ctx (.finite 2))

/-- Each actual selector occurs exactly once, with its original cell membership. -/
def resultCellGroupKeys : List {key // key ∈ resultCellKeys output} :=
  (resultCellKeys output).attach.toList

private lemma resultCellGroupKeys_nodup : (resultCellGroupKeys output).Nodup :=
  Finset.nodup_toList _

private def resultCellPartitionSelected : List (RuntimeEntry .quantum) :=
  (resultCellGroupKeys output).flatMap fun key =>
    resultCellGroupEntries physical sameWires target output key.val

/-- Retain every actual entry outside the selected groups in the unchanged spectator frame. -/
def resultCellGroupFrame : RuntimeCtx .quantum :=
  maskFrame (QuantumLayoutView.atomizedContext ctx)
    (resultCellPartitionSelected physical sameWires target output)

private lemma resultCellPartitionSelected_present :
    resultCellPartitionSelected physical sameWires target output ⊆
      (QuantumLayoutView.atomizedContext ctx).entries := by
  intro entry present
  obtain ⟨key, _, inGroup⟩ := List.mem_flatMap.mp present
  exact (resultCellGroupEntries_sublist physical sameWires target output key.val).subset inGroup

private lemma resultCellPartitionSelected_nodup
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    ((resultCellPartitionSelected physical sameWires target output).map RuntimeEntry.key).Nodup
      := by
  rw [resultCellPartitionSelected, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun key _ => (resultCellGroupContext physical sameWires target output key.val).keysNodup,
    (resultCellGroupKeys_nodup output).imp ?_⟩
  intro first second different
  have addresses : first.val ≠ second.val := fun same => different (Subtype.ext same)
  have separate := resultCellGroupContext_storageDisjoint physical sameWires target distinct
    output addresses
  exact ((RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mp separate).1

/-- The group entries and the preserved frame give one complete original physical view. -/
lemma resultCellPartition_covers
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    ((resultCellGroupKeys output).flatMap (fun key =>
      (resultCellGroupContext physical sameWires target output key.val).entries) ++
        (resultCellGroupFrame physical sameWires target output).entries).Perm
      (QuantumLayoutView.atomizedContext ctx).entries :=
  maskFrame_complete_entries _ _
    (resultCellPartitionSelected_nodup physical sameWires target output distinct)
    (resultCellPartitionSelected_present physical sameWires target output)

end

end QuantumAlg.EncodedBit.WindowLookup
