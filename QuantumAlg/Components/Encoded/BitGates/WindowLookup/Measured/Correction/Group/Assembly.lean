/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Layer
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Parallel
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Coverage
import all QuantumAlg.Core.Execution.Circuit.LayoutView

/-! # The complete fixed correction on the actual measurement and spectator cells -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (oracles : OracleModel)

private abbrev Key := {key // key ∈ resultCellKeys output}

private abbrev groupCtx (key : Key output) : RuntimeCtx .quantum :=
  resultCellGroupContext physical sameWires target output key.val

private def groupedEntries : List (Key output) → List (RuntimeEntry .quantum)
  | [] => (resultCellGroupFrame physical sameWires target output).entries
  | first :: rest => (groupCtx physical sameWires target output first).entries ++
      groupedEntries rest

private lemma groupedEntries_eq (keys : List (Key output)) :
    groupedEntries physical sameWires target output keys =
      keys.flatMap (fun key => (groupCtx physical sameWires target output key).entries) ++
        (resultCellGroupFrame physical sameWires target output).entries := by
  induction keys with
  | nil => rfl
  | cons first rest ih =>
      simp only [groupedEntries, List.flatMap_cons, List.append_assoc, ih]

private abbrev groupedContext (keys : List (Key output))
    (distinctKeys : ((groupedEntries physical sameWires target output keys).map
      RuntimeEntry.key).Nodup)
    (distinctWires : (((groupedEntries physical sameWires target output keys).flatMap
      RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup) : RuntimeCtx .quantum :=
  RuntimeCtx.ofEntries (groupedEntries physical sameWires target output keys)
    distinctKeys distinctWires

private def buildGroups :
    (keys : List (Key output)) →
    (distinctKeys : ((groupedEntries physical sameWires target output keys).map
      RuntimeEntry.key).Nodup) →
    (distinctWires : (((groupedEntries physical sameWires target output keys).flatMap
      RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup) →
    ResultGroupTree oracles
      (groupedContext physical sameWires target output keys distinctKeys distinctWires)
  | [], _, _ => .frame (resultCellGroupFrame physical sameWires target output)
  | first :: rest, distinctKeys, distinctWires => by
      let group := groupCtx physical sameWires target output first
      have keys : (group.keys ++
          (groupedEntries physical sameWires target output rest).map RuntimeEntry.key).Nodup := by
        simpa only [groupedEntries, List.map_append,
          RuntimeCtx.keys, group] using distinctKeys
      have wires : (group.physicalIdx ++
          ((groupedEntries physical sameWires target output rest).flatMap
            RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup := by
        simpa only [groupedEntries, List.flatMap_append,
          List.map_append, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires, group]
          using distinctWires
      have restKeys := (List.nodup_append'.mp keys).2.1
      have restWires := (List.nodup_append'.mp wires).2.1
      let tail := groupedContext physical sameWires target output rest restKeys restWires
      have separate : RuntimeCtx.StorageDisjoint group tail :=
        (RuntimeCtx.storageDisjoint_iff_listDisjoint group tail).mpr
          ⟨(List.nodup_append'.mp keys).2.2, (List.nodup_append'.mp wires).2.2⟩
      exact .pair separate
        (.group (resultCellGroupLocalInput physical sameWires target output first)
          (resultCellGroupX physical sameWires target output first.val oracles)
          (resultCellGroupX_unitDepth physical sameWires target output first.val oracles))
        (buildGroups rest restKeys restWires)

private lemma completeEntries
    (distinct : Function.Injective (fun index => (target.bit index).wire)) :
    (groupedEntries physical sameWires target output (resultCellGroupKeys output)).Perm
      (QuantumLayoutView.atomizedContext ctx).entries := by
  rw [groupedEntries_eq]
  exact resultCellPartition_covers physical sameWires target output distinct

private def completeTree (distinct : Function.Injective (fun index => (target.bit index).wire)) :=
  let coverage := completeEntries physical sameWires target output distinct
  let view := QuantumLayoutView.atomizedContext ctx
  buildGroups physical sameWires target output oracles (resultCellGroupKeys output)
    ((coverage.map RuntimeEntry.key).nodup_iff.mpr view.keysNodup)
    (((coverage.flatMap_right RuntimeEntry.quantumWires).map QuantumWire.identity).nodup_iff.mpr
      view.identitiesNodup)

/-- Every original value selects a fixed arm through its unchanged actual finite read. -/
def resultGroupedCorrection (distinct : Function.Injective (fun index => (target.bit index).wire))
    (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  .quantumLayoutView (QuantumLayoutView.atomize ctx)
    (.embed (ContextEmbedding.alongPermutation (completeEntries physical sameWires target output
      distinct)) ((completeTree physical sameWires target output oracles distinct).code services))

/-- Corrections for repeated readout cells cost at most one quantum step. -/
lemma resultGroupedCorrection_quantumTime_le
    (distinct : Function.Injective (fun index => (target.bit index).wire))
    (services : ClassicalOracleModel)
    (selected : (resultGroupedCorrection physical sameWires target output oracles
      distinct services).Path) :
    (resultGroupedCorrection physical sameWires target output oracles distinct services).quantumTime
      selected ≤ 1 := by
  exact (completeTree physical sameWires target output oracles distinct).quantumTime_le
    services selected

end

end QuantumAlg.EncodedBit.WindowLookup
