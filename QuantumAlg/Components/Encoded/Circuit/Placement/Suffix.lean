/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Entries
import all QuantumAlg.Util.FinPow.BinaryBasis.Append

/-!
# Actual suffix placement beside complete encoded spectators

The physical positions are the existing suffix positions transported along
the same ordered wire equality. Exact source columns keep the full encoded
prefix and every original reference label without allocating a new system.
-/

namespace QuantumAlg.UnitaryCircuit

noncomputable section

open Execution

variable {Left Right : Type} (left : BinaryLabelEncoding Left)
  (right : BinaryLabelEncoding Right) {count : Nat} (target : QuantumLayout count)
  (sameWires : (QubitLayout.canonical (left.width + right.width)).toQuantum.wires = target.wires)

/-- The original suffix positions are retained inside the complete target wire list. -/
def placedBinarySuffixPosition : Fin right.width ↪ Fin count where
  toFun index := positionsOfEqualWires
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    (Fin.natAdd left.width index)
  inj' := by
    intro first second same
    exact Fin.natAdd_injective _ _
      ((positionsOfEqualWires
        (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires).injective
          same)

/-- Each placed source value retains its original binary dimension. -/
lemma placedBinarySuffixDimensions (index : Fin right.width) :
    ((QubitLayout.canonical right.width).toQuantum.wire index).dimension =
      (target.wire (placedBinarySuffixPosition left right target sameWires index)).dimension :=
  (congrArg QuantumWire.dimension (wireAtCorrespondingPosition
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    (Fin.natAdd left.width index))).symm

private abbrev fullBasis (initial : Left × Right) : target.Basis :=
  basisOfEqualWires (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((left.prod right).encode initial))

private lemma suffix_selected (initial : Left × Right) :
    selectedInput (QubitLayout.canonical right.width).toQuantum target
      (placedBinarySuffixPosition left right target sameWires)
      (placedBinarySuffixDimensions left right target sameWires)
      (fullBasis left right target sameWires initial) =
    (QubitLayout.canonical right.width).basisEquiv.symm (right.encode initial.2) := by
  funext index
  apply Fin.ext
  have read := basisOfEqualWires_value
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((left.prod right).encode initial))
    (Fin.natAdd left.width index)
  change (fullBasis left right target sameWires initial
    (placedBinarySuffixPosition left right target sameWires index)).val = _
  exact read.trans (congrArg Fin.val
    (BinaryBasis.bigEndianEquiv_prod_right (left.encode initial.1) (right.encode initial.2) index))

private lemma suffix_complement (spectator : Left) (initial final : Right) :
    target.restrictComplementBasis
      (Finset.univ.map (placedBinarySuffixPosition left right target sameWires))
      (fullBasis left right target sameWires (spectator, final)) =
    target.restrictComplementBasis
      (Finset.univ.map (placedBinarySuffixPosition left right target sameWires))
      (fullBasis left right target sameWires (spectator, initial)) := by
  funext index
  apply Fin.ext
  let positions := positionsOfEqualWires
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
  let original := positions.symm index.val
  have position : positions original = index.val := positions.apply_symm_apply index.val
  have low : original.val < left.width := by
    by_contra outside
    have bound := original.isLt
    let suffix : Fin right.width := ⟨original.val - left.width, by omega⟩
    have original_eq : Fin.natAdd left.width suffix = original := by
      apply Fin.ext
      dsimp only [Fin.val_natAdd, suffix]
      omega
    have member : index.val ∈
        Finset.univ.map (placedBinarySuffixPosition left right target sameWires) := by
      apply Finset.mem_map.mpr
      refine ⟨suffix, Finset.mem_univ _, ?_⟩
      change positions (Fin.natAdd left.width suffix) = index.val
      rw [original_eq, position]
    exact (Finset.mem_compl.mp index.property) member
  let prefixIndex : Fin left.width := ⟨original.val, low⟩
  have prefix_eq : Fin.castAdd right.width prefixIndex = original := Fin.ext rfl
  have initialRead := basisOfEqualWires_value
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((left.prod right).encode (spectator, initial)))
    original
  have finalRead := basisOfEqualWires_value
    (QubitLayout.canonical (left.width + right.width)).toQuantum target sameWires
    ((QubitLayout.canonical _).basisEquiv.symm ((left.prod right).encode (spectator, final)))
    original
  change (fullBasis left right target sameWires (spectator, final) index.val).val =
    (fullBasis left right target sameWires (spectator, initial) index.val).val
  rw [← position, finalRead, initialRead, ← prefix_eq]
  change ((BinaryBasis.bigEndianEquiv (left.width + right.width)).symm
    (prodEquiv (left.encode spectator, right.encode final))
      (Fin.castAdd right.width prefixIndex)).val =
    ((BinaryBasis.bigEndianEquiv (left.width + right.width)).symm
      (prodEquiv (left.encode spectator, right.encode initial))
      (Fin.castAdd right.width prefixIndex)).val
  rw [BinaryBasis.bigEndianEquiv_prod_left, BinaryBasis.bigEndianEquiv_prod_left]

/-- The actual placed source word retains every existing prefix value. -/
lemma placedBinarySuffix_applyNormalized_ket {gates : GateModel} {oracles : OracleModel}
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical right.width).toQuantum)
    (environment : oracles.Interpretation) (spectator : Left) (initial final : Right)
    (actual : body.applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (right.encode initial))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (right.encode final))) :
    (placeAt (QubitLayout.canonical right.width).toQuantum target
      (placedBinarySuffixPosition left right target sameWires)
      (placedBinarySuffixDimensions left right target sameWires) body).applyNormalized environment
      (NormalizedVector.ket (fullBasis left right target sameWires (spectator, initial))) =
      NormalizedVector.ket (fullBasis left right target sameWires (spectator, final)) :=
  placeAt_applyNormalized_ket_of_eq (QubitLayout.canonical right.width).toQuantum target
    (placedBinarySuffixPosition left right target sameWires)
    (placedBinarySuffixDimensions left right target sameWires) body environment _ _ actual _ _
    (suffix_selected left right target sameWires (spectator, initial))
    (suffix_selected left right target sameWires (spectator, final))
    (suffix_complement left right target sameWires spectator initial final)

/-- Every original reference label is retained by the same actual suffix placement. -/
lemma placedBinarySuffix_reference_ket {gates : GateModel} {oracles : OracleModel}
    (body : UnitaryCircuit gates oracles (QubitLayout.canonical right.width).toQuantum)
    (environment : oracles.Interpretation) (spectator : Left) (initial final : Right)
    (actual : body.applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (right.encode initial))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm (right.encode final)))
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor
        ((placeAt (QubitLayout.canonical right.width).toQuantum target
          (placedBinarySuffixPosition left right target sameWires)
          (placedBinarySuffixDimensions left right target sameWires) body).matrix environment)
        (1 : UnitaryOperator Reference) : HilbertOperator (target.register.prod Reference))
      (NormalizedVector.ket (R := target.register.prod Reference)
        (fullBasis left right target sameWires (spectator, initial), reference)).vec =
      (NormalizedVector.ket (R := target.register.prod Reference)
        (fullBasis left right target sameWires (spectator, final), reference)).vec := by
  have placed := placedBinarySuffix_applyNormalized_ket left right target sameWires body
    environment spectator initial final actual
  have vectors := congrArg NormalizedVector.vec placed
  change ((placeAt (QubitLayout.canonical right.width).toQuantum target
    (placedBinarySuffixPosition left right target sameWires)
    (placedBinarySuffixDimensions left right target sameWires) body).matrix environment).applyVec
    (NormalizedVector.ket (fullBasis left right target sameWires (spectator, initial))).vec =
    (NormalizedVector.ket (fullBasis left right target sameWires (spectator, final))).vec at vectors
  change (UnitaryOperator.prodTensor _ (1 : UnitaryOperator Reference)).applyVec _ = _
  rw [← HilbertVector.prodTensor_ket (R := target.register) (S := Reference)
      (fullBasis left right target sameWires (spectator, initial)) reference,
    UnitaryOperator.prodTensor_applyVec_prodTensor, vectors, UnitaryOperator.one_applyVec,
    HilbertVector.prodTensor_ket]

end

end QuantumAlg.UnitaryCircuit
