module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Gates
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Controlled
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources

/-! # Complete native physical maps with retained labels and paid selector accounting -/

namespace QuantumAlg.EncodedBit.StoredNative.PhysicalPlacement

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- Exact action of a complete placed native word, with every saved label retained. -/
lemma stored_native_placed_product_step {Source Saved Target : Type}
    (source : BinaryLabelEncoding Source) (saved : BinaryLabelEncoding Saved)
    (target : BinaryLabelEncoding Target) (layout : FullPlacement (prod source saved) target)
    (gates : List (GateSpec source)) (action : Source → Source)
    (actual : ∀ state, stepList gates state = action state) (state : Target) :
    stepList ((gates.map (GateSpec.prodLeft saved)).map layout.placeGate) state =
      layout.grouping.symm (action (layout.grouping state).1, (layout.grouping state).2) := by
  have placed : stepList ((gates.map (GateSpec.prodLeft saved)).map layout.placeGate) state =
      layout.grouping.symm
        (stepList (gates.map (GateSpec.prodLeft saved)) (layout.grouping state)) :=
    layout.placeGates_step (gates.map (GateSpec.prodLeft saved)) state
  have product : stepList (gates.map (GateSpec.prodLeft saved)) (layout.grouping state) =
      (stepList gates (layout.grouping state).1, (layout.grouping state).2) :=
    GateSpec.stepList_prodLeft saved gates (layout.grouping state)
  have interpreted : (stepList gates (layout.grouping state).1, (layout.grouping state).2) =
      (action (layout.grouping state).1, (layout.grouping state).2) :=
    congrArg (fun result : Source => (result, (layout.grouping state).2))
      (actual (layout.grouping state).1)
  exact placed.trans (congrArg layout.grouping.symm (product.trans interpreted))

/-- A fixed physical map preserves a previously proved ordered append law. -/
lemma stored_native_mapped_append_of {Input Output Result : Type}
    (body : List Input → List Output) (relocate : Output → Result)
    (actual : ∀ first second, body (first ++ second) = body first ++ body second)
    (first second : List Input) :
    (body (first ++ second)).map relocate =
      (body first).map relocate ++ (body second).map relocate := by
  have selected : (body (first ++ second)).map relocate =
      (body first ++ body second).map relocate :=
    congrArg (fun items : List Output => items.map relocate) (actual first second)
  have appended : (body first ++ body second).map relocate =
      (body first).map relocate ++ (body second).map relocate := by
    simp only [List.map_append]
  exact selected.trans appended

/-- Both original outside factors survive the actual two complete product maps. -/
lemma stored_native_outside_step {Workspace Core Extra : Type}
    (workspace : BinaryLabelEncoding Workspace) (core : BinaryLabelEncoding Core)
    (extra : BinaryLabelEncoding Extra) (gates : List (GateSpec core))
    (action : Core → Core) (actual : ∀ state, stepList gates state = action state)
    (state : Workspace × (Core × Extra)) :
    stepList ((gates.map (GateSpec.prodLeft extra)).map (GateSpec.prodRight workspace)) state =
      (state.1, (action state.2.1, state.2.2)) := by
  have outer : stepList
      ((gates.map (GateSpec.prodLeft extra)).map (GateSpec.prodRight workspace)) state =
      (state.1, stepList (gates.map (GateSpec.prodLeft extra)) state.2) :=
    GateSpec.stepList_prodRight workspace _ state
  have inner : stepList (gates.map (GateSpec.prodLeft extra)) state.2 =
      (stepList gates state.2.1, state.2.2) :=
    GateSpec.stepList_prodLeft extra gates state.2
  have interpreted : (stepList gates state.2.1, state.2.2) =
      (action state.2.1, state.2.2) :=
    congrArg (fun result : Core => (result, state.2.2)) (actual state.2.1)
  exact outer.trans (congrArg (fun result : Core × Extra => (state.1, result))
    (inner.trans interpreted))

/-- Static chunk relocation retains the original selectors and transforms only native gates. -/
def relocateChunks {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target} {count : Nat}
    (transform : List (GateSpec source) → List (GateSpec target))
    (chunks : List (StoredNative.Chunk source count)) : List (StoredNative.Chunk target count) :=
  chunks.map fun chunk => ⟨chunk.selector, transform chunk.gates⟩

/-- Physical relocation preserves every original paid selector. -/
lemma stored_native_relocated_count {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target} {count : Nat}
    (transform : List (GateSpec source) → List (GateSpec target))
    (chunks : List (StoredNative.Chunk source count)) :
    StoredNative.optionalCount (relocateChunks transform chunks) =
      StoredNative.optionalCount chunks := by
  simp only [StoredNative.optionalCount, relocateChunks, List.filter_map, List.length_map,
    Function.comp_def]

/-- Every actual false-code path pays all copies and both clears for each selector. -/
lemma stored_native_relocated_classical_weight {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target} {count : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : QubitLayout target.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (inputs : Fin count → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (transform : List (GateSpec source) → List (GateSpec target))
    (chunks : List (StoredNative.Chunk source count))
    (path : (StoredNative.code (services := services) (allowAllocation := false)
      physical same inputs scratch (relocateChunks transform chunks)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((StoredNative.code (services := services) (allowAllocation := false)
        physical same inputs scratch (relocateChunks transform chunks)).resourcePool path) =
          3 * StoredNative.optionalCount chunks := by
  have actual := StoredNative.code_classical_weight (allowAllocation := false)
    physical same inputs scratch (relocateChunks transform chunks) path
  exact actual.trans
    (congrArg (fun value : Nat => 3 * value) (stored_native_relocated_count transform chunks))

end

end QuantumAlg.EncodedBit.StoredNative.PhysicalPlacement
