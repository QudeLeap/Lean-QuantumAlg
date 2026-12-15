/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Tree.Operator
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Indices
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Physical

/-! # Selected group corrections expressed at the original physical result positions -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (environment : oracles.Interpretation)

private abbrev groupedIndices (keys : List (Key output)) :=
  keys.flatMap fun key => resultIndicesInGroup output key.val

private lemma groupedOriginalLeaves_eq_map (keys : List (Key output)) :
    groupedOriginalLeaves physical sameWires target output keys =
      (groupedIndices output keys).map (resultRoleLeaf physical sameWires target output) := by
  unfold groupedOriginalLeaves groupedIndices
  rw [List.map_flatMap]
  apply congrArg (fun groups : Key output → List Leaf => keys.flatMap groups)
  funext key
  simp only [groupLeaves, resultIndicesInGroup, List.map_map, Function.comp_def]

private lemma actualViewLeaves_present (keys : List (Key output))
    (leaf : Leaf) (member : leaf ∈ groupedOriginalLeaves physical sameWires target output keys) :
    leaf.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries := by
  rw [groupedOriginalLeaves_eq_map] at member
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
  exact roleLeafOfForm_present .outcome
    (resultWire physical sameWires (target.bit index))
    (resultWire_qubit physical sameWires (target.bit index)) (output index)

private lemma groupedViewedOperator_native
    (store : Store (QuantumLayoutView.atomizedContext ctx)) :
    groupedViewedOperator physical sameWires target output distinct environment store =
      nativeProductWith Gate.XOp environment store
        (groupedOriginalLeaves physical sameWires target output (resultCellGroupKeys output))
        (actualViewLeaves_present physical sameWires target output
          (resultCellGroupKeys output)) := by
  let keys := resultCellGroupKeys output
  let placement := groupedPlacement physical sameWires target output distinct oracles
  let tree := completeTree physical sameWires target output oracles distinct
  change Tree.liftSelectedOperator placement (tree.operator environment
    (placement.store store).1) = _
  unfold tree completeTree
  rw [buildGroups_selected physical sameWires target output distinct environment]
  exact nativeProduct_liftWith Gate.XOp placement rfl rfl
    (groupedOriginalLeaves physical sameWires target output keys)
    (groupedOriginalLeaves_present physical sameWires target output keys)
    (actualViewLeaves_present physical sameWires target output keys) environment store

private lemma nativeProductWith_congr {caller : RuntimeCtx .quantum} (store : Store caller)
    (first second : List Leaf) (same : first = second)
    (available : ∀ leaf ∈ first, leaf.entries ⊆ caller.entries)
    (preserved : ∀ leaf ∈ second, leaf.entries ⊆ caller.entries)
    (environment : oracles.Interpretation) :
    nativeProductWith Gate.XOp environment store first available =
      nativeProductWith Gate.XOp environment store second preserved := by
  subst second
  rfl

/-- Each original bit contributes exactly the native operator dictated by its actual cell. -/
lemma resultGroupedOperator_physical (store : Store ctx) :
    resultGroupedOperator physical sameWires target output distinct environment store =
      ((groupedIndices output (resultCellGroupKeys output)).map fun index =>
        if decide ((store.read (.storage (output index).toCStorageRef)).toFin = 1) then
          (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp
            (resultWire physical sameWires (target.bit index))
            (resultWire_qubit physical sameWires (target.bit index))).matrix environment
        else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  let wires := resultCellWireEmbedding physical sameWires target distinct
  let qubits := fun index => resultWire_qubit physical sameWires (target.bit index)
  let indices := groupedIndices output (resultCellGroupKeys output)
  let view := QuantumLayoutView.atomize ctx
  change roleViewOperator view (groupedViewedOperator physical sameWires target output distinct
    environment (view.store store)) = _
  refine (congrArg (roleViewOperator view)
    (groupedViewedOperator_native physical sameWires target output distinct environment
      (view.store store))).trans ?_
  have present : ∀ leaf ∈ indices.map
      (fun index => roleLeafOfForm .outcome (wires index) (qubits index) (output index)),
      leaf.entries ⊆ (QuantumLayoutView.atomizedContext ctx).entries := by
    intro leaf member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact roleLeafOfForm_present .outcome (wires index) (qubits index) (output index)
  refine (congrArg (roleViewOperator view)
    (nativeProductWith_congr (view.store store) _ _
      (groupedOriginalLeaves_eq_map physical sameWires target output _) _ present
      environment)).trans ?_
  exact roleProduct_nativeWith_at .outcome Gate.XOp environment store
    wires qubits output indices present

end

end QuantumAlg.EncodedBit.WindowLookup
