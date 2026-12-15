/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger

/-! # Finite labels of the same stored-modulus shared coefficient -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution
open QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native
  (initializationLedger activeLedger outputLedger widened_raw_event_ledger)
open QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
  (signedReductionLedger signed_reduction_event_ledger)

noncomputable section

private def coordinate (model : ExecutionModel) [BitWord.Selected model]
    (label : Resource.ClassicalOpLabel) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) label)

/-- Finite native ledger of the actual shared coefficient, including its stored modulus copy. -/
def finiteCoefficientEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [coordinate model (.wordUnary .copy (width + 1))] +
    ((ResourcePool.ofList [coordinate model (.wordResize width (width + 1))] +
      (initializationLedger model (width + 1) (width + 3) +
        (ResourcePool.scale (2 * (width + 1) + 1) (activeLedger model (width + 1) (width + 3)) +
          outputLedger model (width + 1) (width + 3)))) +
      signedReductionLedger model width)

/-- The shared coefficient uses the exact widened engine and original signed branch ledgers. -/
lemma sharedCoefficientEnvelope_eq_finite (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) :
    sharedCoefficientEnvelope model width = finiteCoefficientEnvelope model width := by
  simp only [sharedCoefficientEnvelope, finiteCoefficientEnvelope, coordinate,
    widened_raw_event_ledger, signed_reduction_event_ledger]

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
