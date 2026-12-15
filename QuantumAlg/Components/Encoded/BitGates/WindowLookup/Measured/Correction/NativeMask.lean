/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.QubitPrimitive
import all QuantumAlg.Components.QubitPrimitive.Placement
import all QuantumAlg.Components.Gates.Construction
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Base.Layout.Quantum
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.UnitaryCircuit
import Mathlib.Data.List.FinRange

/-!
# The existing word correction and the independent owned-bank mask

The original parallel word and the full X/identity product have exactly the
same matrix, including phase. Complete wire records identify the real owned
target positions. Every mask bit is retained, and all spectator states remain
unrestricted. The word interface uses a complete qubit layout; the native
single-wire transport also admits arbitrary-dimensional spectator systems.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution Gate.ClassicalMask

noncomputable section

private lemma native_matrix_position {count : Nat} (layout : QuantumLayout count)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (first second : Fin count) (same : first = second)
    (firstQubit : (layout.wire first).dimension = 2)
    (secondQubit : (layout.wire second).dimension = 2)
    (environment : oracles.Interpretation) :
    (Gate.singleQubitAt layout oracles operator first firstQubit).matrix environment =
      (Gate.singleQubitAt layout oracles operator second secondQubit).matrix environment := by
  cases same
  rfl

private lemma native_matrix_equalWires {leftCount rightCount : Nat}
    (left : QuantumLayout leftCount) (right : QuantumLayout rightCount)
    (sameWires : left.wires = right.wires) (oracles : OracleModel)
    (operator : UnitaryOperator (Qubits 1)) (wire : Fin leftCount)
    (qubit : (left.wire wire).dimension = 2) (environment : oracles.Interpretation) :
    UnitaryOperator.reindex (R := left.register) (S := right.register)
        (basisOfEqualWires left right sameWires)
        ((Gate.singleQubitAt left oracles operator wire qubit).matrix environment) =
      (Gate.singleQubitAt right oracles operator
        (positionsOfEqualWires left right sameWires wire)
        ((congrArg QuantumWire.dimension
          (wireAtCorrespondingPosition left right sameWires wire)).trans qubit)
      ).matrix environment := by
  have countSame : leftCount = rightCount := by
    simpa only [QuantumLayout.wires_length] using congrArg List.length sameWires
  cases countSame
  have positionsSame : positionsOfEqualWires left right sameWires =
      Equiv.refl (Fin leftCount) := by
    ext index
    rfl
  have layoutSame : left = right := by
    apply QuantumLayout.eq_of_wire_eq
    funext index
    have same := wireAtCorrespondingPosition left right sameWires index
    rw [positionsSame] at same
    exact same.symm
  cases layoutSame
  have basisSame : basisOfEqualWires left left sameWires = Equiv.refl left.Basis := by
    ext basis index
    have same := basisOfEqualWires_value left left sameWires basis index
    rw [positionsSame] at same
    exact same
  have transported :
      UnitaryOperator.reindex (R := left.register) (S := left.register)
          (basisOfEqualWires left left sameWires)
          ((Gate.singleQubitAt left oracles operator wire qubit).matrix environment) =
        (Gate.singleQubitAt left oracles operator wire qubit).matrix environment := by
    rw [basisSame]
    apply Subtype.ext
    rfl
  exact transported.trans (native_matrix_position left oracles operator wire _
    (congrArg (fun position : Fin leftCount ≃ Fin leftCount => position wire)
      positionsSame).symm qubit _ environment)

private lemma filtered_native_product {Index : Type} {R : Register}
    (indices : List Index) (selected : Index → Bool) (operator : Index → UnitaryOperator R) :
    ((indices.filter selected).map operator).foldr
        (fun operation accumulated => accumulated * operation) 1 =
      (indices.map fun index => if selected index then operator index else 1).foldr
        (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil => rfl
  | cons index indices ih =>
      cases same : selected index <;> simp [same, ih]

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {width : Nat}

private lemma word_x_native_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width) (target : OwnedTarget ctx width)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      target.layout.wire (target.position index))
    (oracles : OracleModel) (environment : oracles.Interpretation) (index : Fin width) :
    UnitaryOperator.reindex (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
        (((GateSpec.x (word.bit index)).program physical oracles).matrix environment) =
      (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (target.contextPosition index)
        (target.ownedTarget_contextPosition_qubit index)).matrix environment := by
  change UnitaryOperator.reindex
    (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
    ((Gate.singleQubitAt physical.toQuantum oracles Gate.XOp (word.bit index).wire rfl).matrix
      environment) = _
  have transported := native_matrix_equalWires physical.toQuantum ctx.quantumLayout
    sameWires oracles Gate.XOp (word.bit index).wire rfl environment
  have samePosition : target.contextPosition index =
      positionsOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        (word.bit index).wire :=
    target.ownedTarget_contextPosition_unique index _
      (congrArg QuantumWire.identity
        ((wireAtCorrespondingPosition physical.toQuantum ctx.quantumLayout sameWires
          (word.bit index).wire).trans (sameTargets index)))
  exact transported.trans (native_matrix_position ctx.quantumLayout oracles Gate.XOp
    _ _ samePosition.symm _ _ environment)

private lemma word_x_list_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width) (target : OwnedTarget ctx width)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      target.layout.wire (target.position index))
    (oracles : OracleModel) (environment : oracles.Interpretation)
    (indices : List (Fin width)) :
    UnitaryOperator.reindex (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
        (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
        ((GateSpec.programList physical oracles
          (indices.map fun index => GateSpec.x (word.bit index))).matrix environment) =
      (indices.map fun index =>
        (Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp (target.contextPosition index)
          (target.ownedTarget_contextPosition_qubit index)).matrix environment).foldr
            (fun operation accumulated => accumulated * operation) 1 := by
  induction indices with
  | nil =>
      exact UnitaryOperator.unitaryOperator_reindex_one _
  | cons index indices ih =>
      simp only [List.map_cons, GateSpec.programList, UnitaryCircuit.seq_matrix, List.foldr_cons]
      rw [UnitaryOperator.unitaryOperator_reindex_mul, ih,
        word_x_native_matrix physical sameWires word target sameTargets oracles environment index]

/-- The existing parallel word has the independent owned-bank mask's full matrix and phase. -/
lemma wordXProgram_nativeMaskOperator (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (target : OwnedTarget ctx width)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      target.layout.wire (target.position index))
    (oracles : OracleModel) (environment : oracles.Interpretation) (constant : Fin (2 ^ width)) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (wordXProgram physical oracles word distinct constant)).matrix environment =
        target.nativeMaskOperator environment (fun index => constant.val.testBit index.val) := by
  rw [unitaryOfEqualWires_matrix, wordXProgram, GateSpec.parallelProgramList_matrix]
  change UnitaryOperator.reindex
    (R := physical.toQuantum.register) (S := ctx.quantumLayout.register)
    (basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires)
    ((GateSpec.programList physical oracles
      ((Word.constantOneIndices constant).map fun index => GateSpec.x (word.bit index))).matrix
        environment) = _
  rw [word_x_list_matrix physical sameWires word target sameTargets oracles environment]
  unfold Word.constantOneIndices OwnedTarget.nativeMaskOperator
  rw [filtered_native_product]
  simp only [List.map_ofFn, Function.comp_def]

/-- Every actual packed bit, including the highest position, selects the same native mask. -/
lemma wordXProgram_resultConstant_nativeMaskOperator (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : Word encoding width)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (target : OwnedTarget ctx width)
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      target.layout.wire (target.position index))
    (oracles : OracleModel) (environment : oracles.Interpretation)
    (value : CShape.Value (.bits width)) :
    (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
      (wordXProgram physical oracles word distinct (resultConstant value))).matrix environment =
        target.nativeMaskOperator environment (fun index => (value.bitGet index).toBool) := by
  simpa only [resultConstant_testBit] using wordXProgram_nativeMaskOperator
    physical sameWires word distinct target sameTargets oracles environment (resultConstant value)

end

end QuantumAlg.EncodedBit.WindowLookup
