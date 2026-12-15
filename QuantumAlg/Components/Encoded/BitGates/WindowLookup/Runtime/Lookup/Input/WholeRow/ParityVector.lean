/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Word
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.SpanTwo.Select
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path.Decode
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Path
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Selected
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Util.FinPow.BinaryBasis

/-! # Actual written parity bits select one original complete native phase word -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ParityVector

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector width .bit))
  (target : Word encoding width)
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (selector : EncodedBit encoding) (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Decode the bits written by the existing paid row program. -/
def storedWord (stored : CShape.Value (.fixedVector width .bit)) : Fin (2 ^ width) :=
  ⟨Nat.ofBits (fun i : Fin width => (stored.get i).toBool), Nat.ofBits_lt_two_pow _⟩

private abbrev tree (width : Nat) : ActivePrefixTree width :=
  ActivePrefixTree.scan (List.ofFn id) width []

private abbrev flag (index : Fin width) : CInputRef ctx .bit := .vectorGet source index

private def nativeArm (word : Fin (2 ^ width)) :
    UnitaryCircuit AlgorithmGate.model oracles physical.toQuantum :=
  wordMaskParityPhaseProgram physical oracles target distinct selector outside word height

private abbrev placedArm (word : Fin (2 ^ width)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (nativeArm target distinct selector outside physical height word)

private abbrev arm (active : List (Fin width)) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  placedArm target distinct selector outside physical sameWires height (WholeRow.literalWord active)

def code : Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  (tree width).code (flag source) (arm target distinct selector outside physical sameWires height)

def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source target distinct selector outside physical sameWires height).Path :=
  (tree width).record (flag source) (arm target distinct selector outside physical sameWires height)
    store

def pathWord (path : (code (oracles := oracles) (services := services)
    source target distinct selector outside physical sameWires height).Path) : Fin (2 ^ width) :=
  WholeRow.literalWord ((tree width).pathLabel (flag source)
    (arm target distinct selector outside physical sameWires height) path)

private lemma selectedLiteral (store : Store ctx) :
    WholeRow.literalWord ((tree width).selected
      (fun i => (store.read (flag source i)).toBool)) = storedWord (store.read source) := by
  rw [tree, ActivePrefixTree.selected_scan, List.nil_append]
  have bits :
      (fun i : Fin width => (store.read (flag source i)).toBool) =
        (fun i => (storedWord (store.read source)).val.testBit i.val) := by
    funext i
    change ((store.read source).get i).toBool =
      (Nat.ofBits (fun j : Fin width => ((store.read source).get j).toBool)).testBit i.val
    exact (Nat.testBit_ofBits_lt
      (fun j : Fin width => ((store.read source).get j).toBool) i.val i.isLt).symm
  rw [bits]
  change WholeRow.literalWord
    ((Word.constantOneIndices (storedWord (store.read source))).take width) = _
  rw [List.take_of_length_le (Word.constantOneIndices_length_le _), WholeRow.literalWord_original]

lemma record_store (store : Store ctx) :
    (record (oracles := oracles) (services := services)
      source target distinct selector outside physical sameWires height store).1 = store :=
  ActivePrefixTree.record_store _ _ _ store

lemma pathWord_record (store : Store ctx) :
    pathWord source target distinct selector outside physical sameWires height
      (record (oracles := oracles) (services := services)
        source target distinct selector outside physical sameWires height store).2 =
      storedWord (store.read source) := by
  unfold pathWord record
  rw [ActivePrefixTree.pathLabel_record]
  exact selectedLiteral source store

lemma eventTrace_original (path : (code (oracles := oracles) (services := services)
    source target distinct selector outside physical sameWires height).Path) :
    (code source target distinct selector outside physical sameWires height).eventTrace path =
      (nativeArm target distinct selector outside physical height
        (pathWord source target distinct selector outside physical
          sameWires height path)).eventTrace
          BitWord.model services := by
  rw [← unitaryOfEqualWires_trace physical.toQuantum ctx.quantumLayout sameWires
    _ BitWord.model services]
  exact ActivePrefixTree.eventTrace_pathLabel _ _ _ path

lemma eventDepth_original (path : (code (oracles := oracles) (services := services)
    source target distinct selector outside physical sameWires height).Path) :
    (code source target distinct selector outside physical sameWires height).eventDepth path =
      (nativeArm target distinct selector outside physical height
        (pathWord source target distinct selector outside physical
          sameWires height path)).eventDepth
          BitWord.model services := by
  rw [← unitaryOfEqualWires_depth physical.toQuantum ctx.quantumLayout sameWires
    _ BitWord.model services]
  exact ActivePrefixTree.eventDepth_pathLabel _ _ _ path

lemma execute_original
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code source target distinct selector outside physical sameWires height)
      (record source target distinct selector outside physical sameWires height)
      (fun store => (placedArm target distinct selector outside physical sameWires height
        (storedWord (store.read source))).matrix environment.quantum)
      environment Reference state := by
  have same := funext (fun store => congrArg
    (fun word => (placedArm target distinct selector outside physical sameWires height word).matrix
      environment.quantum) (selectedLiteral source store))
  rw [← same]
  exact ActivePrefixTree.execute_record _ _ _ environment Reference state

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.ParityVector
