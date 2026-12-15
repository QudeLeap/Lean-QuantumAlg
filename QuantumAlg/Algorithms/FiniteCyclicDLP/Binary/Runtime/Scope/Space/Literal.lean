/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Cells
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Space
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Workspace
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Attempt
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Placement
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Selection.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Selection.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Model
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Correction.Resources
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Space
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.StateLayout
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.ActiveStep
import all QuantumAlg.Util.Classical.NumberTheory.Extended.ExactWidth
import Mathlib.Tactic.Ring

/-! # Classical width of the actual binary DLP lexical reserve -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open ClassicalRoutines RetryController
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
open ClassicalRoutines.NumberTheory.Checked.Native
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
open ClassicalRoutines.NumberTheory.XGCD.Native

noncomputable section

private abbrev bits (width : Nat) : SpacePool .quantum := SpacePool.ofShape (.bits width)

private lemma bits_zero : bits 0 = 0 := by
  apply SpacePool.ext
  intro axis
  cases axis <;> rfl

private lemma bits_add (first second : Nat) :
    bits first + bits second = bits (first + second) := by
  apply SpacePool.ext
  intro axis
  cases axis <;> rfl

private lemma bits_max (first second : Nat) :
    SpacePool.max (bits first) (bits second) = bits (Nat.max first second) := by
  apply SpacePool.ext
  intro axis
  cases axis <;> rfl

private lemma shape_bits (shape : CShape) :
    (SpacePool.ofShape shape : SpacePool .quantum) = bits shape.bitWidth := by
  apply SpacePool.ext
  intro axis
  cases axis <;> rfl

private lemma word_space (width : Nat) :
    (SpacePool.ofShape (.unsignedWord width) : SpacePool .quantum) = bits width :=
  shape_bits _

private lemma pair_space (left right : CShape) :
    (SpacePool.ofShape (.product left right) : SpacePool .quantum) =
      bits (left.bitWidth + right.bitWidth) :=
  shape_bits _

private lemma flag_space : (SpacePool.ofShape .bit : SpacePool .quantum) = bits 1 :=
  shape_bits _

private lemma shape_sum_bits (shapes : List CShape) :
    ((shapes.map SpacePool.ofShape).sum : SpacePool .quantum) =
      bits (shapes.map CShape.bitWidth).sum := by
  induction shapes with
  | nil => exact bits_zero.symm
  | cons shape shapes ih =>
      simp only [List.map_cons, List.sum_cons, ih, shape_bits shape, bits_add]

private lemma signed_width_eq (width : Nat) : signedWidth width = width + 3 := by
  change ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth (width + 1) = width + 3
  rw [ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq,
    Nat.max_eq_right (by omega : 1 ≤ width + 1)]

private lemma raw_scratch_bits (width : Nat) :
    rawScratchSpace .quantum (width + 1) = bits (12 * width + 27) := by
  simp only [rawScratchSpace, word_space, shape_sum_bits, bits_add]
  apply congrArg bits
  simp only [stateShapes, activeScratchShapes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CShape.bitWidth_unsignedWord,
    CShape.bitWidth_bit, CShape.bitWidth_product,
    ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_eq]
  omega

private lemma signed_selection_bits (width : Nat) :
    checkedSelectionSpaceLimit .quantum width =
      bits (Nat.max (width + 1)
        (Nat.max (2 * width + 4) (3 * (width + 1)) + (2 * width + 4))) := by
  simp only [checkedSelectionSpaceLimit, signedReductionSpaceLimit,
    signedReductionScratchSpace, signedReductionArithmeticSpace,
    negativeCorrectionScratchSpace_eq_bits, ClassicalRoutines.Modular.Reduce.Native.divisionShape,
    ite_true, word_space, pair_space, flag_space, CShape.bitWidth_unsignedWord,
    signed_width_eq, bits_add, bits_max]
  apply congrArg bits
  simp only [Nat.max_eq_max]
  omega

private lemma inverse_active_bits (width : Nat) :
    checkedInverseActiveSpace .quantum width = bits (13 * width + 28) := by
  rw [checkedInverseActiveSpace, raw_scratch_bits, signed_selection_bits, word_space,
    bits_add, bits_max]
  apply congrArg bits
  simp only [Nat.max_eq_max]
  omega

private lemma selected_exposure_bits (width : Nat) :
    selectedRecoveryScratchSpace (kind := .quantum) width true = bits (8 * width + 3) := by
  simp only [selectedRecoveryScratchSpace, ite_true,
    ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryScratchSpace_eq_bits,
    pair_space, CShape.bitWidth_unsignedWord, CShape.bitWidth_bit, bits_add]
  apply congrArg bits
  omega

private lemma floor_scratch_bits (width : Nat) :
    floorScratchSpace .quantum width = bits (34 * width + 43) := by
  simp only [floorScratchSpace, floorExposureSpace, inverse_active_bits, selected_exposure_bits,
    shape_sum_bits, bits_add, bits_max]
  apply congrArg bits
  simp only [preparationShapes, scaleDivisionShape, checkedResultShapes, checkedInverseShapes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    CShape.bitWidth_unsignedWord, CShape.bitWidth_bit, CShape.bitWidth_product,
    signed_width_eq, Nat.max_eq_max]
  omega

private lemma recovery_scratch_bits (width : Nat) :
    recoveryScratchSpace width = bits (36 * width + 51) := by
  simp only [recoveryScratchSpace, attemptScratchSpace, floor_scratch_bits,
    shape_sum_bits, bits_add]
  apply congrArg bits
  simp only [OrderRecovery.Native.selectorShapes, OrderRecovery.Native.attemptShapes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    CShape.bitWidth_unsignedWord, CShape.bitWidth_bit]
  omega

private lemma preparation_scratch_bits (geometry : Geometry) :
    preparationScratchSpace geometry =
      bits (2 * ((geometry.orderWidth + 1) * (geometry.orderWidth + 1) +
        8 * (geometry.orderWidth + 1) + 5)) := by
  rw [preparationScratchSpace, shape_sum_bits]
  apply congrArg bits
  simp only [prepareOwnedShapes, bankWorkShapes,
    bankScalarShapes, suffixShapes, Gate.ClassicalMask.copyShapes,
    List.ofFn_const, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CShape.bitWidth_unsignedWord,
    CShape.bitWidth_bit]
  ring

private lemma control_scratch_bits (geometry : Geometry) :
    (((controlShapes geometry ++ frameShapes geometry.orderWidth geometry.phaseWidth).map
      SpacePool.ofShape).sum : SpacePool .quantum) =
      bits (10 * ((2 * geometry.phaseWidth + geometry.orderWidth + 3) *
        (4608 * (geometry.orderWidth + 1)) + 2) +
        2 * Nat.size (4608 * (geometry.orderWidth + 1)) + geometry.orderWidth + 4) := by
  rw [shape_sum_bits]
  apply congrArg bits
  simp only [controlShapes, frameShapes, powerBits, baseBits, countBits, retryCapacity,
    List.map_append, List.sum_append, List.map_replicate, List.sum_replicate_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, CShape.bitWidth_unsignedWord,
    CShape.bitWidth_bit]
  ring

universe u

/-- Every lexical cell in the accepted runtime allowance contributes exactly its encoded width. -/
lemma runtimeScratchSpace_literal (geometry : Geometry) (G : Type u) [Group G] [Fintype G] :
    runtimeScratchSpace geometry G =
      let n := geometry.orderWidth
      let t := geometry.phaseWidth
      let capacity := 4608 * (n + 1)
      let countBits := Nat.size capacity
      let powerBits := (2 * t + n + 3) * capacity + 2
      SpacePool.ofShape (.bits ((10 * powerBits + 2 * countBits + n + 4) +
        Nat.max (t + 1) (Nat.max (2 * ((n + 1) * (n + 1) + 8 * (n + 1) + 5)) (36 * t + 51)))) := by
  change _ = bits _
  have trivial : ClassicalRoutines.FiniteCyclicDLP.Trivial.Native.zeroActiveSpace
      (model := geometry.model G) geometry.phaseWidth = bits (geometry.phaseWidth + 1) := by
    rw [ClassicalRoutines.FiniteCyclicDLP.Trivial.Native.zeroActiveSpace, shape_sum_bits]
    apply congrArg bits
    simp only [ClassicalRoutines.FiniteCyclicDLP.Trivial.Native.zeroShapes, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, CShape.bitWidth_bit,
      CShape.bitWidth_unsignedWord]
    omega
  rw [runtimeScratchSpace, control_scratch_bits, activeScopeSpace,
    preparation_scratch_bits, recovery_scratch_bits, trivial]
  simp only [bits_add, bits_max]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
