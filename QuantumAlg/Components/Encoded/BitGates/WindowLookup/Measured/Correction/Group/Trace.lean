/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Assembly
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import all QuantumAlg.Core.Base.UnitaryCircuit.Sequence
import all QuantumAlg.Core.Execution.Trace

/-! # Native event trace of each fixed correction path -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution
open scoped BigOperators

noncomputable section

private abbrev xEvent {oracles : OracleModel} (services : ClassicalOracleModel) :
    Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services) :=
  .gate .singleQubit

private lemma nativeLayer_events {oracles : OracleModel} {systems : Nat}
    {layout : QuantumLayout systems}
    (applications : List (GateModel.Application AlgorithmGate.model layout))
    (separate : applications.Pairwise (fun first second =>
      Disjoint first.embedding.selection second.embedding.selection))
    (services : ClassicalOracleModel) :
    (UnitaryCircuit.nativeLayer (oracles := oracles) applications separate).eventTrace
      BitWord.model services = applications.map (fun item => .gate item.coordinate) := by
  have joined (first rest : UnitaryCircuit.LayerPart AlgorithmGate.model oracles layout)
      (disjoint : Disjoint first.placement.selection rest.placement.selection) :
      (first.join rest disjoint).program.eventTrace BitWord.model services =
        first.program.eventTrace BitWord.model services ++
          rest.program.eventTrace BitWord.model services := rfl
  have single (head : GateModel.Application AlgorithmGate.model layout) :
      (UnitaryCircuit.LayerPart.native (oracles := oracles) head).program.eventTrace
        BitWord.model services = [.gate head.coordinate] := rfl
  induction applications with
  | nil => rfl
  | cons first rest previous =>
      change (UnitaryCircuit.LayerPart.join
        (UnitaryCircuit.LayerPart.native first) _ _).program.eventTrace BitWord.model services = _
      rw [joined, single]
      change [.gate first.coordinate] ++
        (UnitaryCircuit.nativeLayer (oracles := oracles) rest _).eventTrace
          BitWord.model services = _
      rw [previous]
      rfl

private lemma group_trace {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (input : CInputRef ctx (.finite 2))
    (arm : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (services : ClassicalOracleModel) (count : Nat)
    (trace : arm.eventTrace BitWord.model services = List.replicate count (xEvent services))
    (path : (resultCellGroupCorrection (operations := BitWord.model) (services := services)
      input arm).Path) :
    ∃ selected ≤ count, (resultCellGroupCorrection input arm).eventTrace path =
      List.replicate selected (xEvent services) := by
  change Unit ⊕ Unit at path
  cases path with
  | inl chosen => exact ⟨count, le_rfl, trace⟩
  | inr skipped => exact ⟨0, Nat.zero_le _, rfl⟩

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (oracles : OracleModel)
  (distinct : Function.Injective (fun index => (target.bit index).wire))

include distinct in
private lemma buildGroups_trace (keys : List (Key output))
    (keyNodup : ((groupedEntries physical sameWires target output keys).map
      RuntimeEntry.key).Nodup)
    (wireNodup : (((groupedEntries physical sameWires target output keys).flatMap
      RuntimeEntry.quantumWires).map QuantumWire.identity).Nodup)
    (services : ClassicalOracleModel)
    (path : ((buildGroups physical sameWires target output oracles keys keyNodup wireNodup).code
      services).Path) :
    ∃ count ≤ (keys.map (fun key => (resultCellIndices output key.val).card)).sum,
      ((buildGroups physical sameWires target output oracles keys keyNodup wireNodup).code
        services).eventTrace path = List.replicate count (xEvent services) := by
  induction keys generalizing services with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons first rest previous =>
      dsimp only [buildGroups, ResultGroupTree.code, Circuit.Path] at path
      obtain ⟨head, headBound, headTrace⟩ := group_trace
        (resultCellGroupLocalInput physical sameWires target output first)
        (resultCellGroupX physical sameWires target output first.val oracles) services
        (resultCellIndices output first.val).card (by
          rw [← resultCellGroup_systemCount physical sameWires target output first.val distinct,
            resultCellGroupX, nativeLayer_events]
          simp only [groupXApplications, Function.comp_def, List.map_ofFn]
          change List.ofFn (fun _ : Fin (groupContext physical sameWires target output
            first.val).systemCount => xEvent (oracles := oracles) services) = _
          exact List.ofFn_const _ _) path.1
      obtain ⟨tail, tailBound, tailTrace⟩ := previous _ _ .empty path.2
      refine ⟨head + tail, Nat.add_le_add headBound tailBound, ?_⟩
      simp only [buildGroups, ResultGroupTree.code, Circuit.eventTrace, headTrace, tailTrace,
        List.map_replicate, Resource.Event.serviceQuantumLeft, Resource.Event.serviceQuantumRight,
        xEvent, List.replicate_add]

/-- Every genuine path selects a subset of the original X events and incurs no other events. -/
lemma resultGroupedCorrection_eventTrace (services : ClassicalOracleModel)
    (path : (resultGroupedCorrection physical sameWires target output oracles
      distinct services).Path) :
    ∃ count ≤ width,
      (resultGroupedCorrection physical sameWires target output oracles
        distinct services).eventTrace
        path = List.replicate count (xEvent services) := by
  have total : ((resultCellGroupKeys output).map
      (fun key => (resultCellIndices output key.val).card)).sum = width := by
    rw [resultCellGroupKeys, Finset.sum_map_toList,
      Finset.sum_attach (resultCellKeys output) (fun key => (resultCellIndices output key).card),
      resultCellIndices_total]
  obtain ⟨count, within, trace⟩ := buildGroups_trace physical sameWires target output oracles
    distinct (resultCellGroupKeys output) _ _ services path
  exact ⟨count, total ▸ within, trace⟩

end

end QuantumAlg.EncodedBit.WindowLookup
