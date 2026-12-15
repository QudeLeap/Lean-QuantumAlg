/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Correction.RolePhysical
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Separated.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # The independent parallel reset has the former member's complete placed operator -/

namespace QuantumAlg.MeasuredUncompute.NumeratorReset.Native

open Execution Gate.ClassicalMask NumeratorMeasurement MAU.Inversion.SharedEEA
open UnitaryCircuit ZReset.BankParallel.Correction

noncomputable section

private abbrev localLayout (width : Nat) := Gate.HadamardLayer.layout width
private abbrev fullLayout (width : Nat) := InverseRuntimeFrame.source width
private abbrev prepared (width : Nat) := (InversePreparation.after width).quantumLayout
private abbrev actual (width : Nat) := (NumeratorMeasurement.context width).quantumLayout

private abbrev suffix (width : Nat) : Fin width ↪ Fin (OutputCopy.encoding width).width :=
  (binarySuffixEmbedding (encoding width).width width).position

private abbrev restored (width : Nat) : Fin (InversePreparation.after width).systemCount ↪
    Fin (NumeratorMeasurement.context width).systemCount :=
  (positionsOfEqualWires (prepared width) (actual width)
    (NumeratorRuntime.frame_wires width)).toEmbedding

private def suffixPorts (width : Nat) : Fin width ↪ Fin (context width).systemCount :=
  ((suffix width).trans (InverseRuntimeFrame.position width)).trans (restored width)

private lemma suffixPorts_eq (width : Nat) : suffixPorts width = wires width := by
  apply Function.Embedding.ext
  intro index
  let predecessor := InverseRuntimeFrame.position width ((suffix width) index)
  have keeps := wireAtCorrespondingPosition (prepared width) (actual width)
    (NumeratorRuntime.frame_wires width) predecessor
  have suffixId := InverseRuntimeFrame.position_identity width ((suffix width) index)
  have chosen : ((actual width).wire (wires width index)).identity =
      (encoding width).width + index.rev.rev.val :=
    congrArg QuantumWire.identity (wire_record width index.rev)
  rw [Fin.rev_rev] at chosen
  apply (actual width).position_eq_of_identity_eq
  exact ((congrArg QuantumWire.identity keeps).trans suffixId).trans chosen.symm

private lemma operatorAt_ports {m n : Nat} (source : QuantumLayout m) (target : QuantumLayout n)
    {left right : Fin m ↪ Fin n} (matchPorts : left = right)
    (leftDims : ∀ i, (source.wire i).dimension = (target.wire (left i)).dimension)
    (rightDims : ∀ i, (source.wire i).dimension = (target.wire (right i)).dimension)
    (operator : UnitaryOperator source.register) :
    operatorAt source target left leftDims operator =
      operatorAt source target right rightDims operator := by
  subst right
  rfl

private lemma placed_member (width : Nat)
    (member : UnitaryCircuit AlgorithmGate.model .empty (localLayout width))
    (environment : OracleModel.empty.Interpretation) :
    (NumeratorRuntime.program width
      (onCanonicalBinarySuffix (encoding width).width member)).matrix environment =
      operatorAt (localLayout width) (actual width) (wires width) (fun index =>
        (qubits width index).symm) (member.matrix environment) := by
  let placement := equalWiresPlacement (prepared width) (actual width)
    (NumeratorRuntime.frame_wires width)
  let suffixProgram := onCanonicalBinarySuffix (encoding width).width member
  have inner : suffixProgram.matrix environment =
      operatorAt (localLayout width) (fullLayout width) (suffix width) (fun _ => rfl)
        (member.matrix environment) :=
    suffix_operatorAt (encoding width).width member environment
  have middle := placeAt_matrix (fullLayout width) (prepared width)
    (InverseRuntimeFrame.position width) (InverseRuntimeFrame.position_dimensions width)
    suffixProgram environment
  unfold NumeratorRuntime.program unitaryOfEqualWires
  rw [embed_matrix]
  change placement.liftOperator ((InverseRuntimeFrame.program width suffixProgram).matrix
    environment) = _
  have outerDim (index : Fin (InversePreparation.after width).systemCount) :
      ((prepared width).wire index).dimension =
        ((actual width).wire (restored width index)).dimension :=
    (congrArg QuantumWire.dimension (wireAtCorrespondingPosition (prepared width)
      (actual width) (NumeratorRuntime.frame_wires width) index)).symm
  have outer := operatorAt_of_embedding (prepared width) (actual width) placement outerDim
    ((InverseRuntimeFrame.program width suffixProgram).matrix environment)
  have frameMatrix : (InverseRuntimeFrame.program width suffixProgram).matrix environment =
      operatorAt (fullLayout width) (prepared width) (InverseRuntimeFrame.position width)
        (InverseRuntimeFrame.position_dimensions width) (suffixProgram.matrix environment) :=
    middle
  refine outer.trans ?_
  change operatorAt (prepared width) (actual width) (restored width) outerDim
    ((InverseRuntimeFrame.program width suffixProgram).matrix environment) = _
  rw [frameMatrix, inner]
  let combined := (InverseRuntimeFrame.position width).trans (restored width)
  have combinedDims (index : Fin (OutputCopy.encoding width).width) :
      ((fullLayout width).wire index).dimension =
        ((actual width).wire (combined index)).dimension :=
    (InverseRuntimeFrame.position_dimensions width index).trans
      (outerDim (InverseRuntimeFrame.position width index))
  have outside := operatorAt_compose (fullLayout width) (prepared width) (actual width)
    (InverseRuntimeFrame.position width) (restored width)
    (InverseRuntimeFrame.position_dimensions width) outerDim
    (operatorAt (localLayout width) (fullLayout width) (suffix width) (fun _ => rfl)
      (member.matrix environment))
  have inside := operatorAt_compose (localLayout width) (fullLayout width) (actual width)
    (suffix width) combined (fun _ => rfl) combinedDims (member.matrix environment)
  have exactPorts : (suffix width).trans combined = wires width := by
    calc
      _ = suffixPorts width := by
        apply Function.Embedding.ext
        intro index
        rfl
      _ = wires width := suffixPorts_eq width
  exact outside.trans (inside.trans (operatorAt_ports _ _ exactPorts _ _ _))

private lemma fixed_mask (width : Nat) (stored : Store (context width)) (index : Fin width) :
    NumeratorResetParallel.selected (NumeratorReset.outcome (stored.read (input width))) index =
      decide ((stored.read (.storage (outcomes width index).toCStorageRef)).toFin = 1) := by
  rw [NumeratorResetParallel.selected, NumeratorReset.outcome_bit]
  let bit := (stored.read (.storage (outcomes width index).toCStorageRef)).toFin
  change decide (bit.val = 1) = decide (bit = 1)
  exact Bool.decide_congr ⟨fun same => Fin.ext same, fun same => congrArg Fin.val same⟩

/-- The real fixed control applies the same entire operator for every retained caller Store. -/
lemma selectedOperator_eq_member (width : Nat) (environment : OracleModel.empty.Interpretation)
    (stored : Store (context width)) :
    roleSelectedOperator (wires width) (qubits width) (outcomes width) (distinct width)
      environment stored =
      (NumeratorRuntime.program width
        (NumeratorReset.member width (stored.read (input width)))).matrix environment := by
  let selected := NumeratorResetParallel.selected
    (NumeratorReset.outcome (stored.read (input width)))
  let body := layer .empty width selected
  have member := placed_member width body environment
  change _ = (NumeratorRuntime.program width
    (onCanonicalBinarySuffix (encoding width).width body)).matrix environment
  rw [member, roleSelectedOperator_physical_fold, operatorAt]
  let addresses := (addressPermutation (localLayout width) (actual width)
    (wires width)).toEmbedding
  let placement := relocatedPlacement (localLayout width) (actual width)
    (wires width) (fun index => (qubits width index).symm)
  have basisSame : UnitaryOperator.reindex (QuantumLayout.relabelBasis (localLayout width)
      addresses) (body.matrix environment) = body.matrix environment := by
    apply Subtype.ext
    funext row column
    rfl
  change _ = placement.liftOperator (UnitaryOperator.reindex
    (QuantumLayout.relabelBasis (localLayout width) addresses) (body.matrix environment))
  rw [basisSame, layer_lift_nativeProduct (actual width) .empty addresses width placement
    selected environment]
  apply congrArg (fun operations : List (UnitaryOperator (context width).register) =>
    operations.foldr (fun operation tail => tail * operation) 1)
  apply congrArg List.ofFn
  funext index
  rw [show selected index = _ from fixed_mask width stored index]
  rfl

end

end QuantumAlg.MeasuredUncompute.NumeratorReset.Native
