/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Groups.Context
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import Mathlib.Data.List.FinRange

/-! # The fixed native X layer selected by one actual measurement cell -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width) (output : Fin width → CWriteRef ctx (.finite 2))
  (key : StorageKey)

private abbrev groupContext := resultCellGroupContext physical sameWires target output key

private def groupXAt
    (position : Fin (groupContext physical sameWires target output key).systemCount) :
    GateModel.Application AlgorithmGate.model
      (groupContext physical sameWires target output key).quantumLayout :=
  Gate.singleQubitApplication _ Gate.XOp position
    (resultCellGroupLocal_qubit physical sameWires target output key position)

private lemma groupXAt_selection
    (position : Fin (groupContext physical sameWires target output key).systemCount) :
    (groupXAt physical sameWires target output key position).embedding.selection = {position} := by
  ext other
  rw [QuantumLayout.Embedding.selection, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
  change (∃ _ : Fin 1, position = other) ↔ other = position
  simp only [exists_const, eq_comm]

private def groupXApplications :=
  (List.ofFn fun position => position).map (groupXAt physical sameWires target output key)

private lemma groupXApplications_disjoint :
    (groupXApplications physical sameWires target output key).Pairwise
      (fun first second => Disjoint first.embedding.selection second.embedding.selection) := by
  rw [groupXApplications, List.pairwise_map]
  have distinct : (List.ofFn
      (fun position : Fin (groupContext physical sameWires target output key).systemCount =>
        position)).Nodup := List.nodup_ofFn.mpr Function.injective_id
  exact distinct.imp fun {first second} different => by
    rw [groupXAt_selection, groupXAt_selection, Finset.disjoint_singleton]
    exact different

/-- Execute one simultaneous layer on exactly the qubits controlled by this cell. -/
def resultCellGroupX (oracles : OracleModel) :
    UnitaryCircuit AlgorithmGate.model oracles
      (groupContext physical sameWires target output key).quantumLayout :=
  UnitaryCircuit.nativeLayer (groupXApplications physical sameWires target output key)
    (groupXApplications_disjoint physical sameWires target output key)

/-- Each group has depth at most one independently of its number of members. -/
lemma resultCellGroupX_unitDepth (oracles : OracleModel) :
    (resultCellGroupX physical sameWires target output key oracles).evaluatedEventDepth
      (fun _ => 1) ≤ 1 := by
  rw [resultCellGroupX, UnitaryCircuit.nativeLayer_unitDepth]
  split <;> omega

/-- The fixed group contributes exactly one real single-qubit event per local system. -/
lemma resultCellGroupX_eventTrace (oracles : OracleModel) :
    (resultCellGroupX physical sameWires target output key oracles).eventTrace =
      List.replicate (groupContext physical sameWires target output key).systemCount
        (.gate .singleQubit) := by
  rw [resultCellGroupX, UnitaryCircuit.nativeLayer_eventTrace]
  simp only [groupXApplications, Function.comp_def, List.map_ofFn]
  change List.ofFn
    (fun _ : Fin (groupContext physical sameWires target output key).systemCount =>
      (.gate .singleQubit : Resource.Event (.quantum AlgorithmGate.model oracles))) = _
  exact List.ofFn_const _ _

end

end QuantumAlg.EncodedBit.WindowLookup
