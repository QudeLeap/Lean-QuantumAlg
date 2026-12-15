/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Frame
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Mask.Product

/-!
# The original resident seed on the complete point frame

The original parallel word contains the selected three tail X gates and the
coefficient-length X gate. Its actual three prefix embeddings and complete
resident placement retain the same four positions and every spectator system.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed

noncomputable section

open EncodedBit MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentReuse.WidthPlacement ControlledResidentWidthPlacement

private def groupedSeedWire (width : Nat)
    (wire : Fin (MAU.Inversion.SharedEEA.encoding width).width) :
    Fin (ControlledResidentFrame.groupedEncoding width).width :=
  Fin.castAdd (ControlledResidentFrame.savedEncoding width).width
    (Fin.castAdd ExternalWord.flags.width (Fin.castAdd (poolEncoding width).width wire))

private lemma seed_orientation_wire (width : Nat) (positive : 0 < width.size) (index : Fin 4) :
    (OutputOrientation.placement width).mappedWire
        ((ResidentSeed.target width positive).bit index).wire =
      ((ResidentSeed.target width positive).bit index).wire := by
  let bit := (ResidentSeed.target width positive).bit index
  apply Fin.ext
  change FullPlacement.wireAddress
    (MAU.Inversion.SharedEEA.encoding width) (MAU.Inversion.SharedEEA.encoding width)
    (OutputOrientation.wireEquiv width) bit.wire.val = bit.wire.val
  rw [FullPlacement.wireAddress, dite_eq_left bit.wire.isLt]
  change OutputOrientation.physicalIndex width bit.wire.val = bit.wire.val
  apply OutputOrientation.physicalIndex_outside
  have actual := ResidentSeed.target_wire width positive index
  change bit.wire.val = _ at actual
  by_cases tail : index.val < 3
  · rw [ite_eq_left tail] at actual
    exact Or.inl (by omega)
  · rw [ite_eq_right tail] at actual
    exact Or.inr (by omega)

private lemma seed_layout_wire (width : Nat) (positive : 0 < width.size) (index : Fin 4) :
    (ControlledResidentFrame.layout width).mappedWire
        (groupedSeedWire width ((ResidentSeed.target width positive).bit index).wire) =
      ((pointTarget width positive).bit index).wire := by
  let wire := ((ResidentSeed.target width positive).bit index).wire
  have selected : (ControlledResidentFrame.selectedLayout width).mappedWire
      (groupedSeedWire width wire) =
        Fin.castAdd (1 + (1 + 1)) (Fin.castAdd width
          (Fin.castAdd (poolEncoding width).width wire)) := by
    have actual : (ControlledResidentFrame.selectedLayout width).mappedWire
        (groupedSeedWire width wire) =
      FullPlacement.Interleave.wires (Scanned.encoding width).width width
        (groupedSeedWire width wire) := by
      apply Fin.ext
      exact dite_eq_left (groupedSeedWire width wire).isLt
    exact actual.trans (FullPlacement.Interleave.wires_data
      (Scanned.encoding width).width width (Fin.castAdd (poolEncoding width).width wire))
  rw [ControlledResidentFrame.layout, FullPlacement.compose_mappedWire, selected]
  change ((((OutputOrientation.placement width).appendRight (poolEncoding width)).appendRight
      (BinaryLabelEncoding.finIdentity width)).appendRight
      ControlledResidentFrame.flagsEncoding).mappedWire
    (Fin.castAdd ControlledResidentFrame.flagsEncoding.width
      (Fin.castAdd (BinaryLabelEncoding.finIdentity width).width
        (Fin.castAdd (poolEncoding width).width wire))) = _
  rw [FullPlacement.appendRight_mappedWire_source,
    FullPlacement.appendRight_mappedWire_source, FullPlacement.appendRight_mappedWire_source]
  rw [seed_orientation_wire]
  rfl

private lemma prefix_maskedProduct {prefixWidth count : Nat} (suffixWidth : Nat)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (positions : Fin count → Fin prefixWidth) (mask : Fin count → Bool)
    (body : UnitaryCircuit AlgorithmGate.model oracles
      (QubitLayout.canonical prefixWidth).toQuantum)
    (environment : oracles.Interpretation)
    (actual : body.matrix environment =
      Gate.maskedProduct (QubitLayout.canonical prefixWidth).toQuantum
        oracles operator positions (fun _ => rfl) mask environment) :
    (UnitaryCircuit.onBinaryPrefix suffixWidth body).matrix environment =
      Gate.maskedProduct (QubitLayout.canonical (prefixWidth + suffixWidth)).toQuantum
        oracles operator (fun index => Fin.castAdd suffixWidth (positions index))
        (fun _ => rfl) mask environment := by
  change (UnitaryCircuit.binaryPrefixEmbedding prefixWidth suffixWidth).liftOperator
    (body.matrix environment) = _
  exact (congrArg
    (UnitaryCircuit.binaryPrefixEmbedding prefixWidth suffixWidth).liftOperator actual).trans
    (Gate.maskedProduct_embedding
      (UnitaryCircuit.binaryPrefixEmbedding prefixWidth suffixWidth) oracles operator positions
      (fun _ => rfl) mask environment)

private lemma grouped_seed_matrix (width : Nat) (positive : 0 < width.size) (tail : BitVec 3)
    (environment : OracleModel.empty.Interpretation) :
    (ControlledResidentSeed.groupedProgram width positive tail).matrix environment =
      Gate.maskedProduct
        (QubitLayout.canonical (ControlledResidentFrame.groupedEncoding width).width).toQuantum
        .empty Gate.XOp
        (fun index => groupedSeedWire width ((ResidentSeed.target width positive).bit index).wire)
        (fun _ => rfl) (fun index => (ResidentSeed.constant tail).val.testBit index.val)
        environment := by
  have initial := WindowLookup.wordXProgram_maskedProduct (QubitLayout.canonical _)
    (ResidentSeed.target width positive) (ResidentSeed.target_distinct width positive)
    .empty environment (ResidentSeed.constant tail)
  change (ResidentSeed.program width positive tail).matrix environment = _ at initial
  have pooled := prefix_maskedProduct
    (prefixWidth := (MAU.Inversion.SharedEEA.encoding width).width) (poolEncoding width).width
    .empty Gate.XOp (fun index => ((ResidentSeed.target width positive).bit index).wire)
    (fun index => (ResidentSeed.constant tail).val.testBit index.val)
    (ResidentSeed.program width positive tail) environment initial
  have controlled := prefix_maskedProduct (prefixWidth := (Scanned.encoding width).width)
    ExternalWord.flags.width .empty Gate.XOp
    (fun index => Fin.castAdd (poolEncoding width).width
      ((ResidentSeed.target width positive).bit index).wire)
    (fun index => (ResidentSeed.constant tail).val.testBit index.val)
    (UnitaryCircuit.onBinaryPrefix (poolEncoding width).width
      (ResidentSeed.program width positive tail)) environment pooled
  exact prefix_maskedProduct (prefixWidth := (ControlledFrame.encoding width).width)
    (ControlledResidentFrame.savedEncoding width).width .empty Gate.XOp
    (fun index => Fin.castAdd ExternalWord.flags.width
      (Fin.castAdd (poolEncoding width).width
        ((ResidentSeed.target width positive).bit index).wire))
    (fun index => (ResidentSeed.constant tail).val.testBit index.val)
    (ControlledFrame.liftProgram width
      (UnitaryCircuit.onBinaryPrefix (poolEncoding width).width
        (ResidentSeed.program width positive tail))) environment controlled

/-- The actual original resident word has the complete X matrix on the four real point targets. -/
lemma original_seed_matrix (width : Nat) (positive : 0 < width.size) (tail : BitVec 3)
    (environment : OracleModel.empty.Interpretation) :
    (ControlledResidentSeed.program width positive tail).matrix environment =
      Gate.maskedProduct (QubitLayout.canonical (Frame.encoding width).width).toQuantum
        .empty Gate.XOp (fun index => ((pointTarget width positive).bit index).wire)
        (fun _ => rfl) (fun index => (ResidentSeed.constant tail).val.testBit index.val)
        environment := by
  rw [ControlledResidentSeed.program, FullPlacement.place, UnitaryCircuit.placeAt_matrix,
    grouped_seed_matrix, Gate.maskedProduct_operatorAt]
  apply Gate.maskedProduct_congr
  exact seed_layout_wire width positive

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeSeed
