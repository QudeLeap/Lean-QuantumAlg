/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Propagation.SourceWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Conjugation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Phase.Program

/-! # The selected dyadic tree gives the original controlled XOR and restored parity phase -/

namespace QuantumAlg.EncodedBit.WindowLookup.MaskTree

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {height : Nat}

private lemma layer_support (forest : Forest encoding (height + 1))
    (edge : CnotEdge encoding) (selected : edge ∈ forest.layer.edges)
    (wire : Fin encoding.width) (contained : wire ∈ edge.support) :
    wire ∈ forest.mask.map EncodedBit.wire := by
  rw [forest_mask_wires]
  let groups := splits forest.intervals forest.distinct
  change edge ∈ edges groups at selected
  obtain ⟨group, member, kept⟩ := List.mem_flatMap.mp selected
  exact split_support_mem forest.distinct group member wire
    (group.edge_support edge kept contained)

/-- Every edge in every real propagation layer acts only on original selected mask wires. -/
lemma Forest.edge_supported (forest : Forest encoding height) (layer : CnotLayer encoding)
    (member : layer ∈ forest.layers) (edge : CnotEdge encoding) (selected : edge ∈ layer.edges)
    (wire : Fin encoding.width) (contained : wire ∈ edge.support) :
    wire ∈ forest.mask.map EncodedBit.wire := by
  induction height with
  | zero => exact (List.not_mem_nil member).elim
  | succ height ih =>
      rw [Forest.layers, List.mem_cons] at member
      rcases member with rfl | later
      · exact layer_support forest edge selected wire contained
      · rw [← descend_mask forest]
        exact ih forest.descend later

private lemma layerWord_disjoint (layers : List (CnotLayer encoding))
    (observed : EncodedBit encoding)
    (separate : ∀ layer ∈ layers, ∀ edge ∈ layer.edges, observed.wire ∉ edge.support) :
    ∀ gate ∈ layerWordGates layers, GateSpec.bitDisjoint observed gate := by
  intro gate member
  obtain ⟨layer, retained, gates⟩ := List.mem_flatMap.mp member
  obtain ⟨edge, selected, rfl⟩ := List.mem_map.mp gates
  have outside := separate layer retained edge selected
  exact ⟨fun same => outside (by simp [CnotEdge.support, same]),
    fun same => outside (by simp [CnotEdge.support, same])⟩

private lemma word_disjoint (forest : Forest encoding height) (observed : EncodedBit encoding)
    (outside : observed.wire ∉ forest.mask.map EncodedBit.wire) :
    ∀ gate ∈ layerWordGates forest.layers, GateSpec.bitDisjoint observed gate :=
  layerWord_disjoint _ _ (fun layer retained edge selected member =>
    outside (forest.edge_supported layer retained edge selected _ member))

private lemma fanIn_disjoint (forest : Forest encoding height) (observed : EncodedBit encoding)
    (outside : observed.wire ∉ forest.mask.map EncodedBit.wire) :
    ∀ gate ∈ layerWordGates (parityFanInWord forest.layers), GateSpec.bitDisjoint observed gate :=
      by
  apply layerWord_disjoint
  intro layer retained edge selected inside
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp retained
  obtain ⟨earlier, kept, rfl⟩ := List.mem_map.mp selected
  exact outside (forest.edge_supported original (List.mem_reverse.mp present) earlier kept _
    (by simpa only [CnotEdge.transpose_support] using inside))

variable {width : Nat} (target : Word encoding width) (constant : Fin (2 ^ width))
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (covered : width ≤ 2 ^ height)
  (selector root : EncodedBit encoding) (different : selector.wire ≠ root.wire)
  (outside : ∀ index, selector.wire ≠ (target.bit index).wire)
  (rootSelected : (wordForest target constant distinct height covered).representatives = [root])

include outside in
private lemma selector_outside :
    selector.wire ∉ (wordForest target constant distinct height covered).mask.map EncodedBit.wire :=
by
  rw [wordForest_mask, List.map_map]
  intro included
  obtain ⟨index, _, same⟩ := List.mem_map.mp included
  exact outside index same.symm

include outside rootSelected in
/-- The dyadic CNOT conjugation gives exactly the original complete dirty-target XOR. -/
lemma wordForest_conjugatedX_realizes (physical : QubitLayout encoding.width)
    (oracles : OracleModel) (environment : oracles.Interpretation) :
    UnitaryCircuit.Realizes encoding
      (conjugatedMaskProgram physical oracles
        (wordForest target constant distinct height covered).layers selector root different)
      environment
      (fun state => if selector.get state then Word.xorConstantStep target constant state
        else state) := by
  let forest := wordForest target constant distinct height covered
  have spread (state : Data) :
      GateSpec.stepList (layerWordGates forest.layers) (root.flip state) =
        flipBits forest.mask (GateSpec.stepList (layerWordGates forest.layers) state) := by
    have actual := forest.action state
    rw [show forest.representatives = [root] from rootSelected] at actual
    exact actual
  have action := conjugatedMaskProgram_realizes physical oracles forest.layers selector root
    different forest.mask (word_disjoint forest selector (selector_outside target constant
      distinct covered selector outside)) spread environment
  refine ⟨fun state => (action.apply_encoded_ket state).trans ?_⟩
  rw [show forest.mask = (Word.constantOneIndices constant).map target.bit
    from wordForest_mask target constant distinct height covered]
  rw [← constantMaskTarget_prefix, constantMaskTarget_flip]

include outside rootSelected in
/-- The reverse transposed tree gives the original exact parity sign and restores the bank. -/
lemma wordForest_conjugatedPhase_applyVec (physical : QubitLayout encoding.width)
    (oracles : OracleModel) (environment : oracles.Interpretation) (state : Data) :
    let forest := wordForest target constant distinct height covered
    (conjugatedParityPhaseProgram physical oracles (parityFanInWord forest.layers)
      selector root different).applyVec environment
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode state))).vec =
      (if selector.get state = true ∧ wordMaskParity target constant state = true
        then (-1 : ℂ) else 1) •
        (NormalizedVector.ket (R := physical.toQuantum.register)
          (physical.basisEquiv.symm (encoding.encode state))).vec := by
  let forest := wordForest target constant distinct height covered
  let layers := parityFanInWord forest.layers
  have preserves (input : Data) :
      selector.get (GateSpec.stepList (layerWordGates layers) input) = selector.get input :=
    GateSpec.stepList_get_of_bitDisjoint _ _ (fanIn_disjoint forest selector
      (selector_outside target constant distinct covered selector outside)) input
  have character (input : Data) :
      root.get (GateSpec.stepList (layerWordGates layers) input) =
        wordMaskParity target constant input := by
    have actual := wordForest_parity target constant distinct height covered input
    dsimp only at actual
    rw [rootSelected] at actual
    simpa only [bitParity, Bool.xor_false] using actual
  exact conjugatedParityPhaseProgram_applyVec physical oracles layers selector root different
    (wordMaskParity target constant) preserves character environment state

end

end QuantumAlg.EncodedBit.WindowLookup.MaskTree
