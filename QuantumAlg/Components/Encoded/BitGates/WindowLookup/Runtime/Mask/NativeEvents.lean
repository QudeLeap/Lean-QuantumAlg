/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.GateCounts
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # The actual fixed mask emits only its original native gate coordinates -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution Execution.ClassicalWorkspace MaskParallel

noncomputable section

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}

private def onlyNativeGates (events : List (Resource.Event (MaskParallel.Model oracles services)))
  : Prop :=
  ∀ event ∈ events, ∃ coordinate : AlgorithmGate.Coordinate, event = .gate coordinate

private lemma onlyGates_append {first rest : List (Resource.Event
  (MaskParallel.Model oracles services))}
    (head : onlyNativeGates first) (tail : onlyNativeGates rest) : onlyNativeGates (first ++ rest)
      := by
  intro event present
  rcases List.mem_append.mp present with earlier | later
  · exact head event earlier
  · exact tail event later

private lemma selectedOnly {count : Nat} (flags : Fin count → CInputRef ctx .bit)
    (branches : Fin count → Circuit (MaskParallel.Model oracles services) ctx ctx false)
    (skip : Circuit (MaskParallel.Model oracles services) ctx ctx false)
    (positions : List (Fin count))
    (selected : ∀ index path, onlyNativeGates ((branches index).eventTrace path))
    (absent : ∀ path, onlyNativeGates (skip.eventTrace path))
    (path : (MaskSelection.code flags branches skip positions).Path) :
    onlyNativeGates ((MaskSelection.code flags branches skip positions).eventTrace path) := by
  induction positions with
  | nil => exact absent path
  | cons index remainder ih =>
      cases path with
      | inl yes => exact selected index yes
      | inr no => exact ih no

private lemma skipOnly (path : (MaskPair.skip (ctx := ctx) (oracles := oracles)
    (services := services)).Path) :
    onlyNativeGates ((MaskPair.skip (ctx := ctx)).eventTrace path) := by
  intro event present
  exact (List.not_mem_nil present).elim

namespace MaskParallel

private lemma layerInterval_only (node : Interval ctx)
    (path : ((Tree.interval node).code (oracles := oracles) services).Path) :
    onlyNativeGates (((Tree.interval node).code services).eventTrace path) := by
  change (MaskPair.code (oracles := oracles) (services := services) node.physical node.sameWires
    node.left node.right node.apart node.first node.second).Path at path
  change onlyNativeGates ((MaskPair.code (oracles := oracles) (services := services)
    node.physical node.sameWires node.left node.right node.apart node.first
      node.second).eventTrace path)
  unfold MaskPair.code
  refine selectedOnly node.first _ _ _ ?_ skipOnly path
  intro left selection
  unfold MaskPair.rightCode
  refine selectedOnly node.second _ _ _ ?_ skipOnly selection
  intro right selected event present
  change event ∈ [.gate .cnot] at present
  exact ⟨.cnot, List.mem_singleton.mp present⟩

private lemma mappedOnly {leftService rightService : ClassicalOracleModel}
    (route : Resource.Event (MaskParallel.Model oracles leftService) →
      Resource.Event (MaskParallel.Model oracles rightService))
    (gate : ∀ coordinate : AlgorithmGate.Coordinate,
      route (.gate coordinate) = .gate coordinate)
    (events : List (Resource.Event (MaskParallel.Model oracles leftService)))
    (holds : onlyNativeGates events) : onlyNativeGates (events.map route) := by
  intro event present
  obtain ⟨prior, member, rfl⟩ := List.mem_map.mp present
  obtain ⟨coordinate, rfl⟩ := holds prior member
  exact ⟨coordinate, gate coordinate⟩

private lemma Tree.onlyGates (tree : Tree ctx) (services : ClassicalOracleModel)
    (path : (tree.code (oracles := oracles) services).Path) :
    onlyNativeGates ((tree.code services).eventTrace path) := by
  induction tree generalizing services with
  | empty => exact skipOnly path
  | interval node => exact layerInterval_only node path
  | @pair left right separate first second firstIH secondIH =>
      let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
      let firstCode := first.code (oracles := oracles) services
      let secondCode := second.code (oracles := oracles) .empty
      change firstCode.Path × secondCode.Path at path
      change onlyNativeGates ((firstCode.eventTrace path.1).map
        (Resource.Event.serviceQuantumLeft join AlgorithmGate.model oracles BitWord.model) ++
          (secondCode.eventTrace path.2).map
            (Resource.Event.serviceQuantumRight join AlgorithmGate.model oracles BitWord.model))
      exact onlyGates_append (mappedOnly _ (fun _ => rfl) _ (firstIH services path.1))
        (mappedOnly _ (fun _ => rfl) _ (secondIH .empty path.2))

private lemma Layout.layer_onlyGates (layout : Layout ctx) (width : Nat) (transpose : Bool)
    (path : (layout.layer (oracles := oracles) (services := services) width transpose).code.Path) :
    onlyNativeGates ((layout.layer (oracles := oracles) (services := services)
      width transpose).code.eventTrace path) := by
  cases transpose
  · exact (groupedTree _ _ _).onlyGates services path
  · exact (groupedTree _ _ _).onlyGates services path

private lemma Layout.layers_onlyGates (layout : Layout ctx) (height : Nat) (transpose : Bool)
    (layer : ParallelLayer ctx oracles services) (present : layer ∈ layout.layers transpose height)
    (path : layer.code.Path) : onlyNativeGates (layer.code.eventTrace path) := by
  induction height generalizing layout with
  | zero => exact (List.not_mem_nil present).elim
  | succ height ih =>
      rw [Layout.layers, List.mem_cons] at present
      rcases present with rfl | later
      · exact layout.layer_onlyGates (2 ^ height) transpose path
      · exact ih (layout.descend (2 ^ height)) later

private lemma sequence_onlyGates (layers : List (ParallelLayer ctx oracles services))
    (holds : ∀ layer ∈ layers, ∀ path, onlyNativeGates (layer.code.eventTrace path))
    (path : (sequence layers).Path) :
    onlyNativeGates ((sequence layers).eventTrace path) := by
  induction layers with
  | nil => exact skipOnly path
  | cons first rest ih =>
      change first.code.Path × (sequence rest).Path at path
      exact onlyGates_append (holds first List.mem_cons_self path.1)
        (ih (fun layer present => holds layer (List.mem_cons_of_mem _ present)) path.2)

private lemma allocatedPass_onlyGates {width : Nat}
    (placement : Gate.ClassicalMask.OwnedTarget ctx width)
    (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
    (height : Nat) (backward transpose : Bool)
    (path : (allocatedPass (oracles := oracles) (services := services) placement cells distinct
      height backward transpose).Path) :
    onlyNativeGates ((allocatedPass placement cells distinct height backward transpose).eventTrace
      path) :=
  sequence_onlyGates _ (fun layer present actual =>
    (Layout.fromAllocated placement cells distinct).layers_onlyGates height transpose layer
      (by
        unfold orderedLayers at present
        cases backward
        · exact present
        · exact List.mem_reverse.mp present) actual) path

end MaskParallel

namespace MaskControlled

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx width)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes width)) (distinct : cells.Distinct)
  (selector : EncodedBit encoding) (target : Fin width → EncodedBit encoding)
  (outside : ∀ index, selector.wire ≠ (target index).wire) (height : Nat)

private lemma pivotOnly (phase : Bool)
    (path : (MaskPivot.code (oracles := oracles) (services := services)
      physical sameWires selector target outside (flags cells) phase).Path) :
    onlyNativeGates ((MaskPivot.code physical sameWires selector target outside
      (flags cells) phase).eventTrace path) := by
  unfold MaskPivot.code
  refine selectedOnly _ _ _ _ ?_ skipOnly path
  intro index selected event present
  cases phase
  · change event ∈ [.gate .cnot] at present
    exact ⟨.cnot, List.mem_singleton.mp present⟩
  · change event ∈ [.gate .singleQubit, .gate .cnot, .gate .singleQubit] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact ⟨.singleQubit, rfl⟩
    · exact ⟨.cnot, rfl⟩
    · exact ⟨.singleQubit, rfl⟩

/-- All native events of the fixed correction are its original physical gate coordinates. -/
lemma controlled_onlyGates (phase : Bool)
    (path : (controlled (oracles := oracles) (services := services) physical sameWires
      placement cells distinct selector target outside height phase).Path) :
    onlyNativeGates ((controlled physical sameWires placement cells distinct selector target outside
      height phase).eventTrace path) := by
  unfold controlled at path ⊢
  obtain ⟨before, center, after⟩ := path
  exact onlyGates_append (allocatedPass_onlyGates placement cells distinct height true phase before)
    (onlyGates_append (pivotOnly physical sameWires cells selector target outside phase center)
      (allocatedPass_onlyGates placement cells distinct height false phase after))

end MaskControlled

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
