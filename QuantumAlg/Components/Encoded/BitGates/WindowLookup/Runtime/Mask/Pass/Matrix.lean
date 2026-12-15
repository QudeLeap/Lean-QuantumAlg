/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Schedule.Agreement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Network
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.EmbeddedCnot

/-! # Complete equality of the actual and source propagation matrices -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution Execution.ClassicalWorkspace Gate.ClassicalMask

noncomputable section

namespace AddressedCnot

variable {firstCount nextCount : Nat} {first : QuantumLayout firstCount}
  {next : QuantumLayout nextCount} {oracles : OracleModel}
  (same : first.wires = next.wires)

private def onEqualWires (gate : AddressedCnot first) : AddressedCnot next where
  control := positionsOfEqualWires first next same gate.control
  target := positionsOfEqualWires first next same gate.target
  distinct selected := gate.distinct ((positionsOfEqualWires first next same).injective selected)
  controlQubit := (congrArg QuantumWire.dimension
    (wireAtCorrespondingPosition first next same gate.control)).trans gate.controlQubit
  targetQubit := (congrArg QuantumWire.dimension
    (wireAtCorrespondingPosition first next same gate.target)).trans gate.targetQubit

private lemma onEqualWires_pair (gate : AddressedCnot first) :
    (onEqualWires same gate).wirePair = gate.wirePair := by
  unfold wirePair onEqualWires
  rw [wireAtCorrespondingPosition, wireAtCorrespondingPosition]

private lemma onEqualWires_pairs (word : List (AddressedCnot first)) :
    (word.map (onEqualWires same)).map wirePair = word.map wirePair := by
  simp only [List.map_map, Function.comp_def, onEqualWires_pair]

private lemma onEqualWires_word_matrix (word : List (AddressedCnot first))
    (environment : oracles.Interpretation) :
    (unitaryOfEqualWires first next same (wordProgram oracles word)).matrix environment =
      wordOperator environment (word.map (onEqualWires same)) := by
  induction word with
  | nil =>
      simp only [wordProgram, List.map_nil, wordOperator, unitaryOfEqualWires_matrix,
        UnitaryCircuit.identity_matrix, UnitaryOperator.unitaryOperator_reindex_one]
  | cons gate rest ih =>
      simp only [wordProgram, List.map_cons, wordOperator, unitaryOfEqualWires_matrix,
        UnitaryCircuit.seq_matrix, UnitaryOperator.unitaryOperator_reindex_mul] at ih ⊢
      rw [ih]
      refine congrArg (wordOperator environment (rest.map (onEqualWires same)) * ·) ?_
      have one := equalWires_cnotAt_matrix first next same oracles gate.control gate.target
        gate.distinct gate.controlQubit gate.targetQubit environment
      rw [unitaryOfEqualWires_matrix] at one
      exact one

end AddressedCnot

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {oracles : OracleModel} {services : ClassicalOracleModel}

private def sourceEdge (physical : QubitLayout encoding.width) (edge : CnotEdge encoding) :
    AddressedCnot physical.toQuantum where
  control := edge.control.wire
  target := edge.target.wire
  distinct := edge.different
  controlQubit := rfl
  targetQubit := rfl

private lemma sourceWord_matrix (physical : QubitLayout encoding.width)
    (layers : List (CnotLayer encoding)) (environment : oracles.Interpretation) :
    (layerWordProgram physical oracles layers).matrix environment =
      (AddressedCnot.wordProgram oracles
        (layers.flatMap fun layer => layer.edges.map (sourceEdge physical))).matrix environment :=
          by
  have serial (edges : List (CnotEdge encoding)) :
      (GateSpec.programList physical oracles (edges.map CnotEdge.gate)).matrix environment =
        AddressedCnot.wordOperator environment (edges.map (sourceEdge physical)) := by
    induction edges with
    | nil => exact UnitaryCircuit.identity_matrix environment
    | cons first rest ih =>
        simp only [List.map_cons, GateSpec.programList, UnitaryCircuit.seq_matrix,
          AddressedCnot.wordOperator, ih]
        rfl
  rw [AddressedCnot.wordProgram_matrix]
  induction layers with
  | nil => exact UnitaryCircuit.identity_matrix environment
  | cons layer rest ih =>
      simp only [layerWordProgram, UnitaryCircuit.seq_matrix, List.flatMap_cons,
        AddressedCnot.wordOperator_append, ih]
      unfold CnotLayer.program
      rw [GateSpec.parallelProgramList_matrix]
      exact congrArg (_ * ·) (serial layer.edges)

/-- The chosen source and the actual layered program have the entire same physical matrix. -/
lemma allocatedOperator_eq_forest {width : Nat} (placement : OwnedTarget ctx width)
    (cells : Cells ctx (copyShapes width)) (distinct : cells.Distinct)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
      (physical.toQuantum.wire (word.bit index).wire).identity)
    (unique : Function.Injective (fun index => (word.bit index).wire))
    (height : Nat) (covered : width ≤ 2 ^ height) (store : Store ctx)
    (backward transpose : Bool) (environment : oracles.Interpretation) :
    allocatedOperator (services := services) placement cells distinct height backward transpose
      environment store =
      (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (layerWordProgram physical oracles
          (orderedForestLayers (MaskTree.wordForest word (savedWord cells store) unique height
            covered) backward transpose))).matrix environment := by
  let sourceLayers := orderedForestLayers (MaskTree.wordForest word (savedWord cells store) unique
    height covered) backward transpose
  let pure := sourceLayers.flatMap fun layer => layer.edges.map (sourceEdge physical)
  let actual := allocatedSelectedWord (oracles := oracles) (services := services) placement cells
    distinct height backward transpose store
  let same : placement.slicedContext.quantumLayout.wires = ctx.quantumLayout.wires :=
    placement.slicedContext.quantumLayout_wires.trans
      (placement.sliceView.quantumWires_eq.symm.trans ctx.quantumLayout_wires.symm)
  have matched := allocatedSelectedWord_pairs (oracles := oracles) (services := services)
    placement cells distinct word (fun bit => (physical.toQuantum.wire bit.wire).identity)
    matching unique height covered store backward transpose
  have wordPairs : actual.map AddressedCnot.wirePair = pure.map AddressedCnot.wirePair := by
    change _ = (sourceLayers.flatMap (fun layer => layer.edges.map (sourceEdge physical))).map _
    refine matched.trans ?_
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro layer _
    rw [List.map_map]
    rfl
  have exactMatrix := AddressedCnot.wordOperator_eq_of_wirePairs environment
    (actual.map (AddressedCnot.onEqualWires same)) (pure.map (AddressedCnot.onEqualWires sameWires))
    ((AddressedCnot.onEqualWires_pairs same actual).trans
      (wordPairs.trans (AddressedCnot.onEqualWires_pairs sameWires pure).symm))
  rw [allocatedOperator_eq_word]
  change (unitaryOfEqualWires _ _ same (AddressedCnot.wordProgram oracles actual)).matrix
    environment = (unitaryOfEqualWires _ _ sameWires
      (layerWordProgram physical oracles sourceLayers)).matrix environment
  have pureMatrix := sourceWord_matrix physical sourceLayers environment
  calc
    _ = _ := (AddressedCnot.onEqualWires_word_matrix same actual environment).trans exactMatrix
    _ = _ := (AddressedCnot.onEqualWires_word_matrix sameWires pure environment).symm
    _ = _ := by
      simp only [unitaryOfEqualWires_matrix]
      rw [pureMatrix]

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
