/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Group
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Frame
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Place the parallel intervals beside the original, unmodified spectator bank -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

private def selectedEntries (groups : List IntervalGroup) : List (RuntimeEntry .quantum) :=
  groups.flatMap (fun group => group.context.entries)

private def entries : List IntervalGroup → RuntimeCtx .quantum → List (RuntimeEntry .quantum)
  | [], frame => frame.entries
  | group :: rest, frame => group.context.entries ++ entries rest frame

private lemma entries_eq (groups : List IntervalGroup) (frame : RuntimeCtx .quantum) :
    entries groups frame = selectedEntries groups ++ frame.entries := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
      simp only [entries, selectedEntries, List.flatMap_cons, List.append_assoc, ih]

private abbrev Identities (data : List (RuntimeEntry .quantum)) : List Nat :=
  (data.flatMap RuntimeEntry.quantumWires).map QuantumWire.identity

private def context (groups : List IntervalGroup) (frame : RuntimeCtx .quantum)
    (keys : ((entries groups frame).map RuntimeEntry.key).Nodup)
    (identities : (Identities (entries groups frame)).Nodup) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (entries groups frame) keys identities

private def placedTree :
    (groups : List IntervalGroup) → (frame : RuntimeCtx .quantum) →
    (keys : ((entries groups frame).map RuntimeEntry.key).Nodup) →
    (identities : (Identities (entries groups frame)).Nodup) →
    Tree (context groups frame keys identities)
  | [], frame, _, _ => .empty frame
  | group :: rest, frame, keys, identities => by
      have keyParts : (group.context.keys ++ (entries rest frame).map RuntimeEntry.key).Nodup := by
        simpa only [entries, List.map_append, RuntimeCtx.keys] using keys
      have wireParts : (group.context.physicalIdx ++ (Identities (entries rest frame))).Nodup := by
        simpa only [entries, Identities, List.flatMap_append, List.map_append,
          RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires] using identities
      have remainingKeys := (List.nodup_append'.mp keyParts).2.1
      have remainingWires := (List.nodup_append'.mp wireParts).2.1
      let remaining := context rest frame remainingKeys remainingWires
      have separate : RuntimeCtx.StorageDisjoint group.context remaining := by
        apply (RuntimeCtx.storageDisjoint_iff_listDisjoint group.context remaining).mpr
        exact ⟨(List.nodup_append'.mp keyParts).2.2, (List.nodup_append'.mp wireParts).2.2⟩
      exact .pair separate (.interval group.interval)
        (placedTree rest frame remainingKeys remainingWires)

variable {caller : RuntimeCtx .quantum} (groups : List IntervalGroup)
  (unique : ((selectedEntries groups).map RuntimeEntry.key).Nodup)
  (present : selectedEntries groups ⊆ caller.entries)

private def frame : RuntimeCtx .quantum :=
  Gate.ClassicalMask.maskFrame caller (selectedEntries groups)

include unique present in
private lemma covers : (entries groups (frame (caller := caller) groups)).Perm caller.entries := by
  rw [entries_eq]
  exact Gate.ClassicalMask.maskFrame_complete_entries caller (selectedEntries groups) unique present

private abbrev groupedCtx : RuntimeCtx .quantum :=
  context groups (frame (caller := caller) groups)
    (((covers groups unique present).map RuntimeEntry.key).nodup_iff.mpr caller.keysNodup)
    ((((covers groups unique present).flatMap_right RuntimeEntry.quantumWires).map
      QuantumWire.identity).nodup_iff.mpr caller.identitiesNodup)

private def groupedTree : Tree (groupedCtx groups unique present) :=
  placedTree groups (frame (caller := caller) groups)
    (((covers groups unique present).map RuntimeEntry.key).nodup_iff.mpr caller.keysNodup)
    ((((covers groups unique present).flatMap_right RuntimeEntry.quantumWires).map
      QuantumWire.identity).nodup_iff.mpr caller.identitiesNodup)

private def placement : ContextEmbedding (groupedCtx groups unique present) caller :=
  ContextEmbedding.alongPermutation (covers groups unique present)

variable {oracles : OracleModel} {services : ClassicalOracleModel}

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- The fixed layer embeds only the original partition, preserving every spectator. -/
def layerCode : Circuit (Model (oracles := oracles) (services := services)) caller caller false :=
  .embed (placement groups unique present)
    ((groupedTree groups unique present).code services)

/-- Placement retains the actual one-step time bound of all parallel selected CNOTs. -/
lemma layerCode_quantumTime
    (path : (layerCode (oracles := oracles) (services := services) groups unique present).Path) :
    (layerCode groups unique present).quantumTime path ≤ 1 := by
  unfold layerCode at path ⊢
  rw [Circuit.quantumTime_embed]
  exact (groupedTree groups unique present).quantumTime_le services path

/-- The complete placed path reads only the actual original entries assigned to its intervals. -/
def layerPath (store : Store caller) :
    (layerCode (oracles := oracles) (services := services) groups unique present).Path :=
  (groupedTree groups unique present).path services
    ((placement groups unique present).store store).1

/-- The separate intervals act on their original locations in the caller's full register. -/
def layerOperator (environment : oracles.Interpretation) (store : Store caller) :
    UnitaryOperator caller.register :=
  let placed := placement groups unique present
  placed.liftUnitary
    ((groupedTree groups unique present).operator environment (placed.store store).1)

/-- All original Store and Reference blocks see exactly the selected original interval gates. -/
lemma layerCode_execute
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (layerCode groups unique present)
      (fun store => (store, layerPath groups unique present store))
      (layerOperator groups unique present environment.quantum) environment Reference state := by
  let tree := groupedTree groups unique present
  let placed := placement groups unique present
  have executed := ContextEmbedding.storeUnitary_record_execute (allocation := false) placed
    (tree.code services) (fun store => (store, tree.path services store))
    (tree.operator environment.quantum) environment
    (fun ref {_} _ prior => tree.execute_record services environment ref prior) Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord
  refine executed.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  exact congrArg (fun store => (store, (entry.2.1, (entry.2.2,
    tree.path services (placed.store entry.1).1)))) (placed.store.symm_apply_apply entry.1)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
