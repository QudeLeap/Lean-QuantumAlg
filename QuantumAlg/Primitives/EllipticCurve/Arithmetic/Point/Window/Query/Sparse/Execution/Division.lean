/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.BinaryLabelEncoding
import all QuantumAlg.Components.Classical.Model.BitWord
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Parameters
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unlookup.Frame
import all QuantumAlg.Components.GateModel.Algorithm
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Kind
import all QuantumAlg.Core.Base.Classical.Oracle
import all QuantumAlg.Core.Base.Gate.Basic
import all QuantumAlg.Core.Base.Gate.Unitary
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Core.Base.Oracle.Model
import all QuantumAlg.Core.Base.Register
import all QuantumAlg.Core.Base.State.Density
import all QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Core.Base.UnitaryCircuit.Construction
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Instrument.Execution
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.ThreeFibers
import all QuantumAlg.Core.Algorithm.ExecutionState.ThreeFibers
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Execution.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Parameters
import all QuantumAlg.Util.Logic.Ite
import all QuantumAlg.Util.Matrix.Contribution

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Enabled

/-! # Actual enabled division with every retained query and reset outcome

The two component equations are proved internally from the actual enabled
queries and the actual division call. A pointwise matrix contribution identity
handles the full returned record without assuming a future caller law.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

/-- Division appends every actual first output and reset/tail coordinate. -/
lemma fullDivisionRetainedRecord_coordinates {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    (let next := Call.Record.stageCompleteRecord physical.frame
      (Call.Sparse.Blocks.head physical .division) (Call.Sparse.Blocks.last physical .division)
      (physical.beforeRecord .division) (physical.tailRecord .division)
      (input.enabledQueryOriginal physical original paths) outcome
     (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2))))) =
      input.fullDivisionRecord physical original paths outcome := by
  rfl

/-- The actual division branch multiplies the real enabled-query operator. -/
lemma fullDivisionRetainedOperator_coordinates
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1)
    (outcome : Call.ResetOutcome (services := services) physical.frame) :
    Call.Sparse.Division.branch physical environment Reference
        (input.enabledQueryOriginal physical original paths) outcome *
      input.enabledQueryOperator physical environment Reference original.1 paths =
        input.fullDivisionOperator physical environment Reference original paths outcome := by
  rfl

lemma original_composed_division_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.enabledDivisionCode physical (services := services)).Path))) :
    (((input.enabledDivisionCode physical).execute environment Reference state).block
      result).matrix =
      ExecutionState.recordedThreeSandwichBlocks state
        (input.fullDivisionRecord physical (services := services) (History := History))
        (input.fullDivisionOperator physical (services := services) (History := History)
          environment Reference) result := by
  have actual :=
    Instrument.CQ.execute_sequenceFullThreeSandwichBlocks_of_second_decisions
      (services := services)
      (gates := AlgorithmGate.model) (oracles := .empty) (operations := BitWord.model)
      (ctx := ctx) (allowAllocation := false)
      (input.enabledQueryCode physical (services := services))
      (physical.code (services := services) .division)
      (input.enabledQueryOriginal physical (services := services))
      (Call.Record.stageCompleteRecord physical.frame
        (Call.Sparse.Blocks.head physical .division)
        (Call.Sparse.Blocks.last physical .division)
        (physical.beforeRecord .division) (physical.tailRecord .division))
      (fun {_} Reference original paths =>
        input.enabledQueryOperator physical environment Reference original.1 paths)
      (fun {History} =>
        Call.Sparse.Division.branch (History := History) physical environment)
      environment
      (fun {_History} _result _original _outcome => Classical.propDecidable _)
      (by
        intro Reference History finite state result
        simpa only [Fintype.sum_unique] using
          input.original_enabled_query_blocks physical environment Reference state result)
      (by
        intro Reference History finite state result
        exact original_call_parameter_blocks physical environment Reference state result)
      Reference state result
  refine actual.trans ?_
  apply ExecutionState.recordedThreeSandwichBlocks_congr
  · intro original paths outcome
    exact input.fullDivisionRetainedRecord_coordinates physical original paths outcome
  · intro original paths outcome
    exact input.fullDivisionRetainedOperator_coordinates physical environment Reference
      original paths outcome

private lemma recorded_division_blocks_with_decisions
    {Original Paths Outcome Returned : Type}
    [Fintype Original] [Fintype Paths] [Fintype Outcome] {Space : Register}
    (state : ExecutionState Original Space)
    (record : Original → Paths → Outcome → Returned)
    (operator : Original → Paths → Outcome → HilbertOperator Space) (result : Returned)
    (decide : ∀ original paths outcome, Decidable (record original paths outcome = result)) :
    ExecutionState.recordedThreeSandwichBlocks state record operator result =
      ∑ original, ∑ paths, ∑ outcome,
        @ite (HilbertOperator Space) (record original paths outcome = result)
          (decide original paths outcome)
          (operator original paths outcome * (state.block original).matrix *
            (operator original paths outcome).conjTranspose) 0 := by
  refine (ExecutionState.recordedThreeSandwichBlocks_apply state record operator result).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro paths _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

lemma original_full_division_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.enabledDivisionCode physical (services := services)).Path))) :
    (((input.enabledDivisionCode physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1,
          ∑ outcome : Call.ResetOutcome (services := services) physical.frame,
            if input.fullDivisionRecord physical original paths outcome = result then
              input.fullDivisionOperator physical environment Reference original paths outcome *
                (state.block original).matrix *
                (input.fullDivisionOperator physical environment Reference original paths
                  outcome).conjTranspose
            else 0 := by
  have composed := input.original_composed_division_blocks physical environment
    Reference state result
  have expanded := recorded_division_blocks_with_decisions state
    (input.fullDivisionRecord physical (services := services) (History := History))
    (input.fullDivisionOperator physical (services := services) (History := History)
      environment Reference) result (fun _ _ _ => inferInstance)
  exact composed.trans expanded


end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (input : Inputs capacity ctx)
    {services : ClassicalOracleModel}

lemma original_full_division_product_blocks
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.enabledDivisionCode physical (services := services)).Path))) :
    (((input.enabledDivisionCode physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ outcomes : (input.Outcome (services := services) 0 ×
          input.Outcome (services := services) 1) ×
          Call.ResetOutcome (services := services) physical.frame,
            if input.fullDivisionRecord physical original outcomes.1 outcomes.2 = result then
              input.fullDivisionOperator physical environment Reference original
                outcomes.1 outcomes.2 *
                (state.block original).matrix *
                (input.fullDivisionOperator physical environment Reference original outcomes.1
                  outcomes.2).conjTranspose
            else 0 := by
  have actual := input.original_full_division_blocks physical environment Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  conv_rhs => rw [Fintype.sum_prod_type]

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
