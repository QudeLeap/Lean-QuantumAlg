/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord.Placement

/-! # Equal-width placement preserves every wire and the complete native word -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

noncomputable section

open QuantumAlg.EncodedBit

private lemma extendedWord_refl (width : Nat) :
    extendedWord (Nat.le_refl width) = Function.Embedding.refl (Fin (width + 3)) := by
  apply Function.Embedding.ext
  intro index
  apply Fin.ext
  change ((extendedWord (Nat.le_refl width)).toFun index).val = index.val
  by_cases payload : index.val < width
  · simp only [extendedWord, dite_eq_left payload]
  · simp only [extendedWord, dite_eq_right payload]
    omega

private lemma binaryWord_refl (width : Nat) :
    binaryWord (Nat.le_refl width) = Function.Embedding.refl (Fin width) := by
  apply Function.Embedding.ext
  intro index
  apply Fin.ext
  simp only [binaryWord_value, Nat.sub_self, Nat.zero_add, Function.Embedding.refl_apply]

private lemma append_refl (left right : Nat) :
    append (Function.Embedding.refl (Fin left)) (Function.Embedding.refl (Fin right)) =
      Function.Embedding.refl (Fin (left + right)) := by
  apply Function.Embedding.ext
  intro index
  change finSumFinEquiv
      (Sum.map (fun value => value) (fun value => value) (finSumFinEquiv.symm index)) = index
  have same : Sum.map (fun value : Fin left => value) (fun value : Fin right => value) = id := by
    funext value
    cases value <;> rfl
  rw [same]
  exact finSumFinEquiv.apply_symm_apply index

/-- Every source field has precisely its original physical wire at equal widths. -/
lemma frameWires_refl (width : Nat) :
    frameWires (Nat.le_refl width) =
      Function.Embedding.refl (Fin (ControlledResidentFrame.encoding width).width) := by
  unfold frameWires
  simp only [extendedWord_refl, binaryWord_refl, BinaryLabelEncoding.finIdentity_width,
    append_refl]
  let scannedWidth := width + 3 + (width + 3) +
    (width.size + width.size + (width.size + width.size) + (1 + 1 + (1 + 1) + 1)) +
    (width.size + 1 + (width.size + 1 + 1))
  change append
      (append (Function.Embedding.refl (Fin scannedWidth))
        (Function.Embedding.refl (Fin width)))
      (Function.Embedding.refl (Fin (1 + (1 + 1)))) =
    Function.Embedding.refl (Fin (scannedWidth + width + (1 + (1 + 1))))
  rw [append_refl, append_refl]

/-- Equal-width placement preserves complete token instances and every ordered physical argument. -/
lemma place_nativeWord_refl {gates : GateModel} {oracles : OracleModel} (width : Nat)
    (body : UnitaryCircuit gates oracles
      (QubitLayout.canonical (ControlledResidentFrame.encoding width).width).toQuantum) :
    (place (Nat.le_refl width) body).nativeWord = body.nativeWord := by
  unfold place WireSubsystem.program FullPlacement.place
  apply UnitaryCircuit.nativeWord_placeAt_onBinaryPrefix
  intro index
  change FullPlacement.wireAddress (subsystem (Nat.le_refl width)).paddedEncoding
    (ControlledResidentFrame.encoding width) (subsystem (Nat.le_refl width)).completedWires
      index.val = index.val
  have bounded : index.val < (subsystem (Nat.le_refl width)).paddedEncoding.width := by
    change index.val < (ControlledResidentFrame.encoding width).width +
      (BinaryLabelEncoding.finIdentity (subsystem (Nat.le_refl width)).complementWidth).width
    have original := index.isLt
    omega
  simp only [FullPlacement.wireAddress, dite_eq_left bounded]
  change ((subsystem (Nat.le_refl width)).completedWires
    (Fin.castAdd (subsystem (Nat.le_refl width)).complementWidth index)).val = index.val
  rw [WireSubsystem.completedWires_source]
  change (frameWires (Nat.le_refl width) index).val = index.val
  rw [frameWires_refl]
  rfl

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement
