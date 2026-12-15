/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Sub.FiniteEnvelope
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Add.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Mul.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient.Resources
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger

/-! # Independent width-only bounds for the original internally loaded field operations -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native

open Execution ClassicalAlgorithms.Modular Modular.Reduce.Native
open NumberTheory.XGCD.Native
  (initializationLedger activeLedger outputLedger widened_raw_event_ledger)
open NumberTheory.Checked.SignedReduction.Native
  (signedReductionLedger signed_reduction_event_ledger)

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]

private lemma measuredLoader_pool_le (width value : Nat) :
    ResourcePool.ofList (ConstantWord.loaderTrace model width
      (List.ofFn (ConstantWord.constantBits width value))) ≤ ConstantWord.envelope model width := by
  simpa only [ConstantWord.envelope, List.length_ofFn] using
    loaderTrace_pool_le (model := model) width (List.ofFn (ConstantWord.constantBits width value))

private def reductionWidthAllowance (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : ResourcePool model :=
  ConstantWord.envelope model (width + 1) +
    ResourcePool.ofList (reductionEvents model sourceWidth width)

private lemma reductionTrace_le_width {width : Nat} (sourceWidth : Nat) (spec : ModulusSpec width) :
    ResourcePool.ofList (loadedReductionTrace model sourceWidth spec) ≤
      reductionWidthAllowance model sourceWidth width := by
  unfold loadedReductionTrace reductionWidthAllowance
  rw [ResourcePool.ofList_append]
  exact add_le_add (measuredLoader_pool_le _ _) le_rfl

/-- The original three prefix operations and both reduction operations, with the paid loader. -/
def additionWidthAllowance (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.ofList (additionPrefixTrace model width) +
    reductionWidthAllowance model (width + 1) width

/-- The actual field-add event trace fits its width-only budget. -/
lemma additionTrace_le_width {width : Nat} (spec : ModulusSpec width) :
    ResourcePool.ofList (additionTrace model spec) ≤ additionWidthAllowance model width := by
  unfold additionTrace additionWidthAllowance
  rw [ResourcePool.ofList_append]
  exact add_le_add le_rfl (reductionTrace_le_width _ spec)

/-- The real product and the full reduction, with the paid modulus loader. -/
def multiplicationWidthAllowance (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.mulFull width width))) + reductionWidthAllowance model (width + width) width

/-- The actual field-product event trace keeps all original native coordinates. -/
lemma multiplicationTrace_le_width {width : Nat} (spec : ModulusSpec width) :
    ResourcePool.ofList (multiplicationTrace model spec) ≤
      multiplicationWidthAllowance model width := by
  unfold multiplicationTrace multiplicationWidthAllowance
  rw [ResourcePool.ofList_cons]
  exact add_le_add le_rfl (reductionTrace_le_width _ spec)

private def coefficientEngineAllowance (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  initializationLedger model (width + 1) (width + 3) +
    (ResourcePool.scale (2 * (width + 1) + 1) (activeLedger model (width + 1) (width + 3)) +
      outputLedger model (width + 1) (width + 3))

/-- The actual modulus loader, width conversion, widened engine and signed reduction. -/
def coefficientWidthAllowance (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ConstantWord.envelope model (width + 1) +
    ((ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize width (width + 1)))] + coefficientEngineAllowance model width) +
      signedReductionLedger model width)

/-- No host modulus value appears in the allowance for the real coefficient routine. -/
lemma coefficientEnvelope_le_width {width : Nat} (spec : ModulusSpec width) :
    coefficientEnvelope model spec ≤ coefficientWidthAllowance model width := by
  unfold coefficientEnvelope coefficientWidthAllowance coefficientEngineAllowance
  rw [widened_raw_event_ledger, signed_reduction_event_ledger]
  exact add_le_add (measuredLoader_pool_le _ _) le_rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native
