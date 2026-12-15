/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Util.Matrix.Contribution

/-! # The actual cleared native contribution in complete retained coordinates

The equality is pointwise in the original Store, all query/reset/native outcomes
and an arbitrary matrix weight. It contains no State, execution equation, finite
History dictionary or caller-supplied execution certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs

private lemma clearedRetainedRecord_coordinates {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) (nativeOutcome : Unit) :
    (let actual := input.fullDivisionRecord physical original paths outcome
     let next := nativeRetainedRecord (services := services) physical
       (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
       actual nativeOutcome
     (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) =
       input.fullClearedRecord physical original paths outcome := by
  rfl

private lemma clearedRetainedOperator_coordinates {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) (nativeOutcome : Unit) :
    nativeRetainedOperator (services := services) physical
        (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
        environment Reference (input.fullDivisionRecord physical original paths outcome)
        nativeOutcome *
      input.fullDivisionOperator physical environment Reference original paths outcome =
        input.fullClearedOperator physical environment Reference original paths outcome := by
  rfl

/-- Clearing retains the actual Store, hidden state and all chronological outcomes. -/
lemma fullClearedRetainedContribution_coordinates {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) (nativeOutcome : Unit)
    (weight : HilbertOperator (ctx.register.prod Reference))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.clearedDivisionCode physical (services := services)).Path))) :
    (if (let actual := input.fullDivisionRecord physical original paths outcome
         let next := nativeRetainedRecord (services := services) physical
           (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
           actual nativeOutcome
         (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) = result then
      (nativeRetainedOperator (services := services) physical
          (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
          environment Reference (input.fullDivisionRecord physical original paths outcome)
          nativeOutcome *
        input.fullDivisionOperator physical environment Reference original paths outcome) *
          weight *
        (nativeRetainedOperator (services := services) physical
            (Enable.inverseProgram capacity physical.stream physical.width physical.widthBound)
            environment Reference (input.fullDivisionRecord physical original paths outcome)
            nativeOutcome *
          input.fullDivisionOperator physical environment Reference original paths
            outcome).conjTranspose
    else 0) =
      (if input.fullClearedRecord physical original paths outcome = result then
        input.fullClearedOperator physical environment Reference original paths outcome *
          weight *
          (input.fullClearedOperator physical environment Reference original paths
            outcome).conjTranspose
      else 0) := by
  exact QuantumAlg.MatrixFibers.retained_contribution_congr
    (clearedRetainedRecord_coordinates physical input original paths outcome nativeOutcome)
    (clearedRetainedOperator_coordinates physical input environment Reference original paths
      outcome nativeOutcome)
    weight result

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
