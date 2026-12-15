/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Network

/-! # Reversing the order inside a disjoint CNOT layer retains its complete action -/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

namespace CnotLayer

private lemma endpoint_disjoint (observed : EncodedBit encoding) (edge : CnotEdge encoding)
    (absent : observed.wire ∉ edge.support) : GateSpec.bitDisjoint observed edge.gate :=
  ⟨fun same => absent (by simp [CnotEdge.support, same]),
    fun same => absent (by simp [CnotEdge.support, same])⟩

private lemma word_commutes_with_edge (first : CnotEdge encoding)
    (edges : List (CnotEdge encoding))
    (separate : ∀ edge ∈ edges, Disjoint first.support edge.support) (state : Data) :
    GateSpec.stepList (edges.map CnotEdge.gate) (first.gate.step state) =
      first.gate.step (GateSpec.stepList (edges.map CnotEdge.gate) state) := by
  have disjoint (observed : EncodedBit encoding) (included : observed.wire ∈ first.support) :
      ∀ gate ∈ edges.map CnotEdge.gate, GateSpec.bitDisjoint observed gate := by
    intro gate member
    obtain ⟨edge, present, rfl⟩ := List.mem_map.mp member
    exact endpoint_disjoint observed edge (fun overlap =>
      Finset.disjoint_left.mp (separate edge present) included overlap)
  change GateSpec.stepList (edges.map CnotEdge.gate)
      (cnotStep first.control first.target state) =
    cnotStep first.control first.target (GateSpec.stepList (edges.map CnotEdge.gate) state)
  have control := disjoint first.control (by simp [CnotEdge.support])
  have target := disjoint first.target (by simp [CnotEdge.support])
  unfold cnotStep
  rw [GateSpec.stepList_get_of_bitDisjoint _ _ control]
  split
  · exact GateSpec.stepList_flip_comm_of_bitDisjoint _ _ target state
  · rfl

private lemma reverse_edges_step (edges : List (CnotEdge encoding))
    (separate : edges.Pairwise (fun first second => Disjoint first.support second.support))
    (state : Data) :
    GateSpec.stepList (edges.reverse.map CnotEdge.gate) state =
      GateSpec.stepList (edges.map CnotEdge.gate) state := by
  induction edges generalizing state with
  | nil => rfl
  | cons first rest ih =>
      obtain ⟨firstSeparate, laterSeparate⟩ := List.pairwise_cons.mp separate
      have reversed (edge : CnotEdge encoding) (present : edge ∈ rest.reverse) :
          Disjoint first.support edge.support :=
        firstSeparate edge (List.mem_reverse.mp present)
      rw [List.reverse_cons, List.map_append, GateSpec.stepList_append]
      change first.gate.step (GateSpec.stepList (rest.reverse.map CnotEdge.gate) state) =
        GateSpec.stepList (rest.map CnotEdge.gate) (first.gate.step state)
      rw [← word_commutes_with_edge first rest.reverse reversed, ih laterSeparate]

/-- The two orders of the disjoint physical layer give the same action on every encoded input. -/
lemma reverse_step (layer : CnotLayer encoding) (state : Data) :
    GateSpec.stepList layer.reverse.gates state = GateSpec.stepList layer.gates state :=
  reverse_edges_step layer.edges layer.separate state

end CnotLayer

/-- Reversing only the physical layer order suffices for the complete inverse on encoded data. -/
lemma reverseLayerWord_step (layers : List (CnotLayer encoding)) (state : Data) :
    GateSpec.stepList (layerWordGates (layers.map CnotLayer.reverse)) state =
      GateSpec.stepList (layerWordGates layers) state := by
  induction layers generalizing state with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.map_cons, layerWordGates, List.flatMap_cons, GateSpec.stepList_append] at ih ⊢
      rw [first.reverse_step, ih]

end

end QuantumAlg.EncodedBit.WindowLookup
