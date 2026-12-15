/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Barrel.Parallel.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Size
import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Arithmetic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Windows

/-! # Static sizes of the actual signed remainder and coefficient operations -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

open EncodedBit

private lemma remainder_address (width : Nat) (positive : 1 ≤ width) :
    SizeBound (ArithmeticAddress.remainderProgram width positive) 4 55 := by
  have constant : SizeBound
      (ArithmeticAddress.constantProgram width (ArithmeticAddress.remainderConstant width)) 4 1 :=
    (SizeBound.native_list _ _).enlarge_factor (by decide)
  have subtract (field : ArithmeticGeometry.Field) :
      SizeBound (ArithmeticAddress.subtractProgram width positive field) 4 17 :=
    Addition.TTK.WordPlacement.subtractProgram_size_le
      (ArithmeticAddress.placement width positive field)
  exact SizeBound.seq constant (SizeBound.seq (subtract .coefficient)
    (SizeBound.seq (subtract .quotient) (subtract .shift)))

private lemma pair_alignment (width : Nat) :
    SizeBound (ArithmeticAlignment.Parallel.pairProgram width .shift) 3 (2 * width.size + 1) := by
  unfold SizeBound
  have bound := (ArithmeticAlignment.Parallel.frame width .shift).program_size
    (QubitLayout.canonical _) .empty (ArithmeticAlignment.permutation width)
    (PermutationBarrel.binaryStages width.size)
  simpa only [ArithmeticAlignment.Parallel.pairProgram, PermutationBarrel.binaryStages,
    List.length_map, List.length_finRange, Nat.add_assoc] using bound.le

private lemma remainder_prepare (width : Nat) (positive : 1 ≤ width) :
    SizeBound (RemainderAddress.Parallel.prepareProgram width positive) 4
      (57 + 2 * width.size) :=
  (SizeBound.seq (remainder_address width positive)
    ((pair_alignment width).enlarge_factor (by decide))).enlarge_overhead (by omega)

private lemma remainder_operation (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    SizeBound (RemainderAddress.Parallel.program width positive signed) 8
      (221 + 6 * width.size) :=
  (SizeBound.predicate (remainder_prepare width positive) (remainder_window_size width signed)
    (by decide)).enlarge_overhead (by omega)

private lemma coefficient_window (width : Nat) (signed : Bool) :
    SizeBound (CoefficientWindow.program width signed) 8 50 := by
  have source : SizeBound (CoefficientWindow.sourceProgram width signed) 8 49 :=
    remainder_window_size width signed
  exact SizeBound.place (CoefficientFrame.placement width) source

private lemma coefficient_operation (width : Nat) (positive : 1 ≤ width) (signed : Bool) :
    SizeBound (CoefficientAddress.program width positive signed) 8 54 :=
  SizeBound.predicate ((SizeBound.native_list _ _).enlarge_factor (by decide))
    (coefficient_window width signed) (by decide)

private lemma body_size (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    SizeBound (arithmeticBody width positive signed coefficient) 16 (441 + 12 * width.size) := by
  cases coefficient <;> cases signed
  · exact SizeBound.enlarge_overhead
      ((remainder_operation width positive false).enlarge_factor (by decide)) (by omega)
  · exact (remainder_operation width positive true).dagger.enlarge_overhead (by omega)
  · exact (coefficient_operation width positive false).dagger.enlarge_overhead (by omega)
  · exact SizeBound.enlarge_overhead
      ((coefficient_operation width positive true).enlarge_factor (by decide)) (by omega)

private lemma geometry_remainder (width : Nat) (positive : 1 ≤ width) :
    SizeBound (ArithmeticGeometry.remainderProgram width positive) 4 55 := by
  have constant : SizeBound
      (ArithmeticGeometry.constantProgram width (ArithmeticGeometry.remainderConstant width))
        4 1 :=
    (SizeBound.native_list _ _).enlarge_factor (by decide)
  have subtract (field : ArithmeticGeometry.Field) :
      SizeBound (ArithmeticGeometry.subtractProgram width positive field) 4 17 :=
    Addition.TTK.WordPlacement.subtractProgram_size_le
      (ArithmeticGeometry.placement width positive field)
  exact SizeBound.seq constant (SizeBound.seq (subtract .coefficient)
    (SizeBound.seq (subtract .quotient) (subtract .shift)))

private lemma geometry (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    SizeBound (ControlledArithmeticToggle.geometryProgram width positive coefficient) 4 55 := by
  cases coefficient
  · exact geometry_remainder width positive
  · have native : SizeBound (ArithmeticGeometry.runtimeCoefficientProgram width positive) 2 1 :=
      SizeBound.native_list _ _
    exact (native.enlarge_factor (by decide)).enlarge_overhead (by decide)

private lemma validity_tree (width : Nat) (tree : WindowLookup.SelectorTrie
    (NumberTheory.SharedEEA.ScanMetadata.addressWidth width)) :
    SizeBound ((GeometryValidity.frame width).program (QubitLayout.canonical _) .empty
      (GeometryValidity.callback width) tree) 4 1 :=
  (GeometryValidity.frame width).program_size_le_of_leaf_bound (QubitLayout.canonical _) .empty
    (GeometryValidity.callback width) tree 1 (by decide) (by decide)
    (fun _ => ((SizeBound.native_gate _ _).enlarge_factor (by decide)).enlarge_overhead (by decide))

private lemma validity (width : Nat) : SizeBound (GeometryValidity.fullProgram width) 4 5 := by
  have mask : SizeBound ((GeometryValidity.maskGate width).program
      (QubitLayout.canonical _) .empty) 4 0 :=
    (SizeBound.native_gate _ _).enlarge_factor (by decide)
  have negative : SizeBound (GeometryValidity.negativeProgram width) 4 3 :=
    SizeBound.seq mask (SizeBound.seq (validity_tree width (GeometryValidity.tree width)) mask)
  exact SizeBound.seq negative (validity_tree width (GeometryValidity.highTree width))

private lemma conjunction (width : Nat) (signed coefficient : Bool) :
    SizeBound (ControlledArithmeticConjunction.program width signed coefficient) 6 17 := by
  have check : SizeBound (ControlledFrame.liftProgram width
      (GeometryValidity.fullProgram width)) 6 6 :=
    (SizeBound.at_prefix _ (validity width)).enlarge_factor (by decide)
  have phase : SizeBound (ControlledArithmeticPhase.program width signed coefficient) 6 1 :=
    (SizeBound.native_list _ _).enlarge_factor (by decide)
  exact SizeBound.seq check (SizeBound.seq phase (SizeBound.seq check phase))

private lemma toggle (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    SizeBound (ControlledArithmeticToggle.program width positive signed coefficient) 6 186 := by
  have prep : SizeBound (ControlledFrame.liftProgram width
      (ControlledArithmeticToggle.geometryProgram width positive coefficient)) 4 56 :=
    SizeBound.at_prefix ExternalWord.flags.width (geometry width positive coefficient)
  exact SizeBound.predicate prep (conjunction width signed coefficient) (by decide)

private lemma instruction_size (width : Nat) (positive : 1 ≤ width) (signed coefficient : Bool) :
    SizeBound (instructionProgram width positive signed coefficient) 16
      (816 + 12 * width.size) := by
  have guard := (toggle width positive signed coefficient).enlarge_factor
    (after := 16) (by decide)
  exact SizeBound.enlarge_overhead
    (SizeBound.seq guard (SizeBound.seq
      (SizeBound.at_prefix _ (body_size width positive signed coefficient)) guard)) (by omega)

private lemma arithmetic_size (width : Nat) (positive : 1 ≤ width) (coefficient : Bool) :
    SizeBound (arithmeticProgram width positive coefficient) 16 (1635 + 24 * width.size) := by
  have middle : SizeBound
      (ControlledSourceWord.program width (ControlledArithmeticBlocks.signGates width coefficient))
        16 1 :=
    (SizeBound.native_list _ _).enlarge_factor (by decide)
  exact SizeBound.enlarge_overhead
    (SizeBound.seq (instruction_size width positive (!coefficient) coefficient)
      (SizeBound.seq middle (instruction_size width positive coefficient coefficient))) (by omega)

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
