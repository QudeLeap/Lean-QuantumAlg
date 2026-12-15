/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Space
import all QuantumAlg.Util.Classical.NumberTheory.Extended.Bounds

/-! # Classical space coordinates of the original three-cell raw recovery exposure -/

namespace QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

open Execution QuantumAlg.ClassicalRoutines QuantumAlg.ClassicalRoutines.NumberTheory
open QuantumAlg.ClassicalRoutines.FiniteCyclicDLP Checked.SignedReduction

noncomputable section

/-- The raw engine retains exactly its five word and seven widened coefficient registers. -/
lemma rawScratchSpace_eq_shape {kind : ProblemKind} (width : Nat) :
    XGCD.Native.rawScratchSpace kind width = SpacePool.ofShape
      (.bits (5 * width +
        7 * ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth width + 1)) := by
  ext axis
  cases axis with
  | classicalBits =>
      simp [XGCD.Native.rawScratchSpace, XGCD.Native.stateShapes, XGCD.Native.activeScratchShapes,
        SpacePool.ofShape, XGCD.PureXGCD.executionCoefficientWidth, CShape.bitWidth]
      omega
  | quantumSystems dimension =>
      simp [XGCD.Native.rawScratchSpace, XGCD.Native.stateShapes, XGCD.Native.activeScratchShapes,
        SpacePool.ofShape, XGCD.PureXGCD.executionCoefficientWidth]

/-- Successive signed reductions respect their width-based lexical allowance. -/
lemma signedReductionSpace_le_shape {kind : ProblemKind} (width : Nat) :
    Checked.SignedReduction.Native.signedReductionSpaceLimit kind width ≤
      SpacePool.ofShape (.bits (6 * width + 7 * signedWidth width + 7)) := by
  intro axis
  cases axis with
  | classicalBits =>
      simp [Checked.SignedReduction.Native.signedReductionSpaceLimit,
        Checked.SignedReduction.Native.signedReductionScratchSpace,
        Checked.SignedReduction.Native.signedReductionArithmeticSpace,
        Checked.SignedReduction.Native.negativeCorrectionScratchSpace,
        Modular.Reduce.Native.divisionShape, SpacePool.ofShape, SpacePool.max, Nat.max_eq_max,
        CShape.bitWidth]
      omega
  | quantumSystems dimension =>
      simp [Checked.SignedReduction.Native.signedReductionSpaceLimit,
        Checked.SignedReduction.Native.signedReductionScratchSpace,
        Checked.SignedReduction.Native.signedReductionArithmeticSpace,
        Checked.SignedReduction.Native.negativeCorrectionScratchSpace,
        Modular.Reduce.Native.divisionShape, SpacePool.ofShape, SpacePool.max]

private lemma checkedInverseActiveSpace_eq_shape {kind : ProblemKind} (width : Nat) :
    Checked.Native.checkedInverseActiveSpace kind width =
      SpacePool.ofShape (.bits (6 * width + 7 * signedWidth width + 7)) := by
  have bounded := signedReductionSpace_le_shape (kind := kind) width
  rw [Checked.Native.checkedInverseActiveSpace, rawScratchSpace_eq_shape]
  ext axis
  have bound := bounded axis
  cases axis with
  | classicalBits =>
      simp_all [Checked.Native.checkedSelectionSpaceLimit, SpacePool.ofShape, SpacePool.max,
        Nat.max_eq_max,
        signedWidth, xgcdWidth, XGCD.PureXGCD.executionCoefficientWidth, CShape.bitWidth]
      omega
  | quantumSystems dimension =>
      simp_all [Checked.Native.checkedSelectionSpaceLimit, SpacePool.ofShape, SpacePool.max,
        signedWidth, xgcdWidth, XGCD.PureXGCD.executionCoefficientWidth]

private lemma checkedRecoveryActiveSpace_eq_shape {kind : ProblemKind} (width : Nat) :
    RawRecovery.Native.checkedRecoveryActiveSpace kind width =
      SpacePool.ofShape (.bits (8 * width + 9 * signedWidth width + 9)) := by
  rw [RawRecovery.Native.checkedRecoveryActiveSpace, checkedInverseActiveSpace_eq_shape]
  simp only [RawRecovery.Native.selectedRecoveryScratchSpace, ite_true,
    NormalizedRecovery.Native.recoveryScratchSpace_eq_bits]
  ext axis
  cases axis with
  | classicalBits =>
      simp [Checked.Native.checkedInverseShapes, FiniteCyclicDLP.OutputShape,
        SpacePool.ofShape, SpacePool.max, Nat.max_eq_max, CShape.bitWidth]
      omega
  | quantumSystems dimension =>
      simp [Checked.Native.checkedInverseShapes, FiniteCyclicDLP.OutputShape,
        SpacePool.ofShape, SpacePool.max]

/-- The raw exposure retains its three actual output cells and reusable scratch. -/
lemma singleExposureActiveSpace_eq_shape {kind : ProblemKind} (width : Nat) :
    RawRecovery.Native.singleExposureActiveSpace kind width =
      SpacePool.ofShape (.bits (9 * width + 9 * signedWidth width + 10)) := by
  rw [RawRecovery.Native.singleExposureActiveSpace,
    RawRecovery.Native.checkedExposurePersistentSpace, checkedRecoveryActiveSpace_eq_shape]
  ext axis
  cases axis with
  | classicalBits =>
      simp [RawRecovery.Native.checkedResultShapes, SpacePool.ofShape, SpacePool.max,
        Nat.max_eq_max,
        CShape.bitWidth]
      omega
  | quantumSystems dimension =>
      simp [RawRecovery.Native.checkedResultShapes, SpacePool.ofShape, SpacePool.max]

end

end QuantumAlg.ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native
