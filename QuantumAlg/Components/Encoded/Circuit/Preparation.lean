/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Layout.Signature
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Execution.Preparation.Coordinates
import all QuantumAlg.Core.Execution.Preparation.Borrowed.Positions
import all QuantumAlg.Util.FinPow.BinaryBasis.Append

/-!
# Encoded coordinates of preparation before a nonempty register

The preparation interpreter joins fresh qubits to the complete old register.
Equality of the actual ordered wire lists identifies that join with a product
encoding. Every old coordinate, including padding and unused systems, is retained.
The identity also holds when either encoded register has width zero.
-/

namespace QuantumAlg.EncodedPreparation

open Execution

noncomputable section

variable {Left Right : Type} (left : BinaryLabelEncoding Left)
  (right : BinaryLabelEncoding Right) {ctx : RuntimeCtx .quantum}
  (key : StorageKey) (newPhysical : QubitLayout left.width)
  (fresh : key ∉ ctx.keys)
  (disjoint : List.Disjoint newPhysical.toQuantum.identities ctx.physicalIdx)
  (oldPhysical : QubitLayout right.width)
  (oldWires : oldPhysical.toQuantum.wires = ctx.quantumLayout.wires)
  (fullPhysical : QubitLayout (left.width + right.width))
  (fullWires : fullPhysical.toQuantum.wires =
    (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout.wires)

/-- The actual basis assembly is the complete product encoding in the same physical wire order. -/
lemma prepared_basis (leftValue : Left) (rightValue : Right) :
    preparedLocalBasisEquiv ctx key newPhysical.toQuantum fresh disjoint
      (newPhysical.basisEquiv.symm (left.encode leftValue),
        basisOfEqualWires oldPhysical.toQuantum ctx.quantumLayout oldWires
          (oldPhysical.basisEquiv.symm (right.encode rightValue))) =
      basisOfEqualWires fullPhysical.toQuantum
        (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout fullWires
        (fullPhysical.basisEquiv.symm
          ((BinaryLabelEncoding.prod left right).encode (leftValue, rightValue))) := by
  let newBasis := newPhysical.basisEquiv.symm (left.encode leftValue)
  let oldBasis := basisOfEqualWires oldPhysical.toQuantum ctx.quantumLayout oldWires
    (oldPhysical.basisEquiv.symm (right.encode rightValue))
  let fullBasis := fullPhysical.basisEquiv.symm
    ((BinaryLabelEncoding.prod left right).encode (leftValue, rightValue))
  funext position
  obtain ⟨index, rfl⟩ :=
    (positionsOfEqualWires fullPhysical.toQuantum
      (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout
      fullWires).surjective position
  apply Fin.ext
  refine Fin.addCases (fun first => ?_) (fun last => ?_) index
  · have atNew : positionsOfEqualWires fullPhysical.toQuantum
        (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout
        fullWires (Fin.castAdd right.width first) =
        PreparationBorrowed.fullPositionEquiv ctx key newPhysical.toQuantum fresh disjoint
          (.inl first) := by
      apply Fin.ext
      rfl
    have encoded : (newBasis first).val =
        (fullBasis (Fin.castAdd right.width first)).val := by
      change ((BinaryBasis.bigEndianEquiv left.width).symm (left.encode leftValue) first).val =
        ((BinaryBasis.bigEndianEquiv (left.width + right.width)).symm
          (prodEquiv (left.encode leftValue, right.encode rightValue))
            (Fin.castAdd right.width first)).val
      exact congrArg (fun bit : Fin 2 => bit.val)
        (BinaryBasis.bigEndianEquiv_prod_left
          (left.encode leftValue) (right.encode rightValue) first).symm
    exact (congrArg (fun position =>
      (preparedLocalBasisEquiv ctx key newPhysical.toQuantum fresh disjoint
        (newBasis, oldBasis) position).val) atNew).trans
      ((preparedLocalBasisEquiv_new_value ctx key newPhysical.toQuantum fresh disjoint
        newBasis oldBasis first).trans
        (encoded.trans (basisOfEqualWires_value fullPhysical.toQuantum
          (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout
          fullWires fullBasis (Fin.castAdd right.width first)).symm))
  · let oldPosition := positionsOfEqualWires oldPhysical.toQuantum ctx.quantumLayout
      oldWires last
    have atOld : positionsOfEqualWires fullPhysical.toQuantum
        (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout
        fullWires (Fin.natAdd left.width last) =
        PreparationBorrowed.fullPositionEquiv ctx key newPhysical.toQuantum fresh disjoint
          (.inr oldPosition) := by
      apply Fin.ext
      rfl
    have encoded : (oldPhysical.basisEquiv.symm (right.encode rightValue) last).val =
        (fullBasis (Fin.natAdd left.width last)).val := by
      change ((BinaryBasis.bigEndianEquiv right.width).symm (right.encode rightValue) last).val =
        ((BinaryBasis.bigEndianEquiv (left.width + right.width)).symm
          (prodEquiv (left.encode leftValue, right.encode rightValue))
            (Fin.natAdd left.width last)).val
      exact congrArg (fun bit : Fin 2 => bit.val)
        (BinaryBasis.bigEndianEquiv_prod_right
          (left.encode leftValue) (right.encode rightValue) last).symm
    exact (congrArg (fun position =>
      (preparedLocalBasisEquiv ctx key newPhysical.toQuantum fresh disjoint
        (newBasis, oldBasis) position).val) atOld).trans
      ((preparedLocalBasisEquiv_old_value ctx key newPhysical.toQuantum fresh disjoint
        newBasis oldBasis oldPosition).trans
        ((basisOfEqualWires_value oldPhysical.toQuantum ctx.quantumLayout oldWires
          (oldPhysical.basisEquiv.symm (right.encode rightValue)) last).trans
          (encoded.trans (basisOfEqualWires_value fullPhysical.toQuantum
            (ctx.addOwnedLayout key newPhysical.toQuantum fresh disjoint).quantumLayout
            fullWires fullBasis (Fin.natAdd left.width last)).symm)))

end

end QuantumAlg.EncodedPreparation
