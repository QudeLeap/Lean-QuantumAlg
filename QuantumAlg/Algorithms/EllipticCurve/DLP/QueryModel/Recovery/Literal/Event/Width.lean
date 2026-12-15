/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.QuantumSpace
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Sampling.Reuse.Coordinates
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.FiniteWidthAllowance
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Sub.FiniteEnvelope
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.TailResources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger

/-! # Width-based native event allowance for the original declared ECDLP circuit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery

open Execution ClassicalAlgorithms.EllipticCurve ClassicalAlgorithms.Modular ClassicalRoutines
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open FiniteCyclicDLP.RawRecovery.Native NumberTheory.Checked.Native
open NumberTheory.Checked.SignedReduction.Native
  (signedReductionLedger signed_reduction_event_ledger)
open NumberTheory.XGCD.Native
  (initializationLedger activeLedger outputLedger widened_raw_event_ledger)
open scoped BigOperators

noncomputable section

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}
variable {model : ExecutionModel} [BitWord.Selected model]

private lemma actual_modulusLoader_le {width : Nat} (spec : ModulusSpec width) :
    ResourcePool.ofList (ConstantWord.loaderTrace model (width + 1)
      (List.ofFn (ConstantWord.constantBits (width + 1) spec.modulus))) ≤
        ConstantWord.envelope model (width + 1) := by
  simpa only [ConstantWord.envelope, List.length_ofFn] using
    ClassicalRoutines.EllipticCurve.Field.Native.loaderTrace_pool_le (model := model) (width + 1)
      (List.ofFn (ConstantWord.constantBits (width + 1) spec.modulus))

private def preparationWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ((measuredDecodeEnvelope (model := model) (width + width) +
    ResourcePool.ofList (Word.Split.splitTrace (model := model) width width)) +
    (ConstantWord.envelope model (width + 1) +
      ResourcePool.ofList (preparationSeedEvents model width))) +
    ((ResourcePool.ofList (scaleBodyEvents (model := model) width) +
      ResourcePool.ofList (scaleBodyEvents (model := model) width)) +
        preparationFinalEnvelope model width)

private lemma originalPreparation_le_width {width : Nat} (spec : ModulusSpec width) :
    preparationEnvelope model spec ≤ preparationWidthAllowance model width := by
  unfold preparationEnvelope preparationWidthAllowance
  exact add_le_add (add_le_add le_rfl (add_le_add (actual_modulusLoader_le spec) le_rfl)) le_rfl

omit [BitWord.Selected model] in
private lemma maximum_zero (pool : ResourcePool model) : ResourcePool.max pool 0 = pool := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_zero, Nat.max_zero]

private def rawInverseWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  initializationLedger model (width + 1) (width + 3) +
    (ResourcePool.scale (2 * (width + 1) + 1) (activeLedger model (width + 1) (width + 3)) +
      outputLedger model (width + 1) (width + 3))

private def inverseWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ConstantWord.envelope model (width + 1) +
    ((ResourcePool.ofList [.classicalOperation
        (BitWord.selectedCoordinate (execution := model) (.wordResize width (width + 1)))] +
      rawInverseWidthAllowance model width) +
      (ResourcePool.ofList (checkedDecisionEvents model width) + signedReductionLedger model width))

private lemma originalInverse_le_width {width : Nat} (spec : ModulusSpec width) :
    checkedInverseEnvelope model spec ≤ inverseWidthAllowance model width := by
  unfold checkedInverseEnvelope inverseWidthAllowance rawInverseWidthAllowance
    checkedSelectionEnvelope
  rw [widened_raw_event_ledger, signed_reduction_event_ledger, maximum_zero]
  exact add_le_add (actual_modulusLoader_le spec) le_rfl

private def exposureWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  preparationWidthAllowance model width +
    (inverseWidthAllowance model width + ResourcePool.ofList (selectedExposureEvents model
      width true))

private lemma originalExposure_le_width {width : Nat} (spec : ModulusSpec width) :
    singleExposureEnvelope model spec ≤ exposureWidthAllowance model width := by
  unfold singleExposureEnvelope exposureWidthAllowance checkedExposureEnvelope
  exact add_le_add (originalPreparation_le_width spec) (add_le_add (originalInverse_le_width spec)
    le_rfl)

omit [BitWord.Selected model] in
private lemma scale_mono (count : Nat) {small large : ResourcePool model}
    (included : small ≤ large) : ResourcePool.scale count small ≤ ResourcePool.scale count large :=
  ResourcePool.le_iff_count.mpr fun event => by
    simpa only [ResourcePool.count_scale] using
      Nat.mul_le_mul_left count (ResourcePool.le_iff_count.mp included event)

private def scalarWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (field sample : Nat) : ResourcePool model :=
  let add := ClassicalRoutines.EllipticCurve.Add.Native.additionWidthEnvelope model field
  ResourcePool.ofList (ClassicalRoutines.EllipticCurve.Add.Native.infinityTrace model field) +
    ResourcePool.scale sample (add + add)

private lemma originalScalar_le_width {field : Nat} (spec : CurveSpec field) (sample : Nat) :
    ClassicalRoutines.EllipticCurve.ScalarMul.Native.scalarEnvelope model spec sample ≤
      scalarWidthAllowance model field sample := by
  unfold ClassicalRoutines.EllipticCurve.ScalarMul.Native.scalarEnvelope scalarWidthAllowance
  have included := ClassicalRoutines.EllipticCurve.Add.Native.additionEnvelope_le_width
    (model := model) spec
  exact add_le_add le_rfl (scale_mono sample (add_le_add included included))

private def verificationWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (field sample : Nat) : ResourcePool model :=
  let conjunction := ResourcePool.ofList
    [.classicalOperation (BitWord.selectedCoordinate (execution := model) (.bit .and))]
  scalarWidthAllowance model field sample +
    (ClassicalRoutines.EllipticCurve.PointEquality.coreEnvelope model field +
      (conjunction + conjunction))

private lemma originalVerification_le_width {field : Nat} (spec : CurveSpec field) (sample : Nat) :
    verificationEnvelope model spec sample ≤ verificationWidthAllowance model field sample := by
  unfold verificationEnvelope verificationStageEnvelope verificationWidthAllowance
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero]
  exact add_le_add (originalScalar_le_width spec sample) le_rfl

private def attemptWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (field sample : Nat) : ResourcePool model :=
  exposureWidthAllowance model sample + verificationWidthAllowance model field sample +
    FirstAccepted.nativeEnvelope model sample

private lemma originalAttempt_le_width {field sample : Nat}
    (spec : CurveSpec field) (order : ModulusSpec sample) :
    attemptEnvelope model spec order ≤ attemptWidthAllowance model field sample := by
  unfold attemptEnvelope attemptWidthAllowance
  exact add_le_add (add_le_add (originalExposure_le_width order)
    (originalVerification_le_width spec sample)) le_rfl

private def samplingWidthAllowance (I : ECDLPInstance E) (field sample : Nat) :
    ResourcePool (Sampling.executionModel I) :=
  ResourcePool.singleton (model := Sampling.executionModel I)
      (.gate AlgorithmGate.Coordinate.singleQubit) (Scalar.roundSingleQubit field sample) +
    ResourcePool.singleton (model := Sampling.executionModel I)
      (.gate AlgorithmGate.Coordinate.cnot) (Scalar.roundCnot sample) +
    ResourcePool.singleton (model := Sampling.executionModel I) (.oracle Coordinate.groupAction) +
    ResourcePool.singleton (model := Sampling.executionModel I)
      (.measurement (2 : ℕ+)) (Scalar.roundMeasurements field sample)

/-- The genuine binary preparation, native rounds and terminal pack use fixed coordinates. -/
def eventWidthAllowance (I : ECDLPInstance E) (field sample count : Nat) :
    ResourcePool (Sampling.executionModel I) :=
  ResourcePool.scale (Scalar.qubits field sample) (ResourcePool.singleton
      (model := Sampling.executionModel I) (.preparation (2 : ℕ+))) +
    (ResourcePool.scale count (samplingWidthAllowance I field sample +
      attemptWidthAllowance (Sampling.executionModel I) field sample) +
      ResourcePool.ofList (model := Sampling.executionModel I)
        [.classicalOperation (Resource.ClassicalOpLabel.nominalEncoding (.packOption sample))])

/-- Every exact original event allowance is bounded by the public geometry and round count. -/
lemma originalEvents_le_width (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (nontrivial : 2 ≤ (problem I).order) (count : Nat) :
    eventBudget I expansion nontrivial count ≤
      eventWidthAllowance I (fieldWidth E) (scalarWidth I) count := by
  have sample := reused_sampling_scalar_pool_le I expansion
  rw [original_qubits_scalar] at sample
  have sampling : Sampling.Reuse.eventBudget I expansion ≤
      samplingWidthAllowance I (fieldWidth E) (scalarWidth I) := by
    simpa only [samplingWidthAllowance, Scalar.roundSingleQubit, Scalar.roundCnot,
      Scalar.roundMeasurements, scalarWidth] using sample
  unfold eventBudget tailEventBudget sampledRecoveryEnvelope sampledAttemptsEnvelope
    eventWidthAllowance
  rw [whole_initialization_budget, original_qubits_scalar]
  exact add_le_add le_rfl (add_le_add (scale_mono count (add_le_add sampling
    (originalAttempt_le_width (model := Sampling.executionModel I) (curve E)
      (modulus I nontrivial)))) le_rfl)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Canonical.QueryModel.Recovery
