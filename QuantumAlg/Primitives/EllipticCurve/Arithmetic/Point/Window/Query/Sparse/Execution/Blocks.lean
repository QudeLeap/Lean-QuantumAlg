/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState.ThreeFibers
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native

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
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks.Full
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

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Contribution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Division
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Native

/-! # The actual cleared division interpreter with every original retained fiber

The actual division product law is consumed internally. The inverse native
program is the original one. The native sequencing theorem retains all
coordinates; its final pointwise conversion is the maintained contribution
identity and introduces no execution assumption for the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- Grouping the two middle native domains retains all four complete state fibers. -/
lemma grouped_three_sandwich_blocks_apply
    {Original Paths Reset Clear Label : Type}
    [Fintype Original] [Fintype Paths] [Fintype Reset] [Fintype Clear] {R : Register}
    (state : ExecutionState Original R)
    (record : Original → Paths → Reset → Clear → Label)
    (operator : Original → Paths → Reset → Clear → HilbertOperator R) (returned : Label)
    {decisions : ∀ original paths reset clear,
      Decidable (record original paths reset clear = returned)} :
    ExecutionState.recordedThreeSandwichBlocks
        (FirstOutcome := Paths × Reset) (SecondOutcome := Clear) state
        (fun original outcome clear => record original outcome.1 outcome.2 clear)
        (fun original outcome clear => operator original outcome.1 outcome.2 clear) returned =
      ∑ original, ∑ paths, ∑ reset, ∑ clear,
        @ite (HilbertOperator R) (record original paths reset clear = returned)
          (decisions original paths reset clear)
          (operator original paths reset clear * (state.block original).matrix *
            (operator original paths reset clear).conjTranspose) 0 := by
  rw [ExecutionState.recordedThreeSandwichBlocks_apply]
  apply Finset.sum_congr rfl
  intro original _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro paths _
  apply Finset.sum_congr rfl
  intro reset _
  apply Finset.sum_congr rfl
  intro clear _
  split_ifs <;> rfl

lemma original_sequence_native_three_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding capacity).width).toQuantum)
    {Outcome : Type} [Fintype Outcome]
    (first : Circuit (Call.Control.model services) ctx ctx false)
    (record : {History : Type} → Store ctx × (services.HiddenState × History) → Outcome →
      Store ctx × (services.HiddenState × (History × first.Path)))
    (operator : {History : Type} → (Reference : Register) →
      Store ctx × (services.HiddenState × History) → Outcome →
        HilbertOperator (ctx.register.prod Reference))
    (environment : (Call.Control.model services).Environment)
    (firstEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)) result,
      ((first.execute environment Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Outcome,
          if record original outcome = result then
            operator Reference original outcome * (state.block original).matrix *
              (operator Reference original outcome).conjTranspose
          else 0)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (first.seq (physical.native (services := services) program)).Path))) :
    ((((first.seq (physical.native program)).execute environment Reference state).block
      result).matrix) =
      ExecutionState.recordedThreeSandwichBlocks state
        (fun original outcome nativeOutcome =>
          let next := nativeRetainedRecord (services := services) physical program
            (record original outcome) nativeOutcome
          (next.1, (next.2.1, (next.2.2.1.1, (next.2.2.1.2, next.2.2.2)))))
        (fun original outcome nativeOutcome =>
          nativeRetainedOperator (services := services) physical program environment
            Reference (record original outcome) nativeOutcome *
              operator Reference original outcome) result := by
  have actual := original_sequence_native_blocks (services := services) physical program
    first record operator environment firstEquation Reference state result
  refine actual.trans ?_
  rw [ExecutionState.recordedThreeSandwichBlocks_apply]
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  apply Finset.sum_congr rfl
  intro nativeOutcome _
  split_ifs <;> rfl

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

lemma original_full_cleared_three_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.clearedDivisionCode physical (services := services)).Path))) :
    (((input.clearedDivisionCode physical).execute environment Reference state).block
      result).matrix =
      ExecutionState.recordedThreeSandwichBlocks state
        (fun original
            (outcomes : (input.Outcome (services := services) 0 ×
              input.Outcome (services := services) 1) ×
              Call.ResetOutcome (services := services) physical.frame) (_ : Unit) =>
          input.fullClearedRecord physical (services := services) (History := History)
            original outcomes.1 outcomes.2)
        (fun original
            (outcomes : (input.Outcome (services := services) 0 ×
              input.Outcome (services := services) 1) ×
              Call.ResetOutcome (services := services) physical.frame) (_ : Unit) =>
          input.fullClearedOperator physical (services := services) (History := History)
            environment Reference original outcomes.1 outcomes.2) result := by
  let program := Enable.inverseProgram capacity physical.stream physical.width physical.widthBound
  have actual := original_sequence_native_three_blocks (services := services) physical program
    (Outcome := (input.Outcome (services := services) 0 ×
      input.Outcome (services := services) 1) ×
      Call.ResetOutcome (services := services) physical.frame)
    (input.enabledDivisionCode physical (services := services))
    (fun {History} original outcomes =>
      input.fullDivisionRecord physical (History := History) original outcomes.1 outcomes.2)
    (fun {History} Reference original outcomes =>
      input.fullDivisionOperator physical environment (History := History) Reference
        original outcomes.1 outcomes.2)
    environment
    (by
      intro Reference History finite state result
      exact input.original_full_division_product_blocks physical environment Reference state result)
    Reference state result
  refine actual.trans ?_
  apply ExecutionState.recordedThreeSandwichBlocks_congr
  · intro original outcomes nativeOutcome
    cases nativeOutcome
    rfl
  · intro original outcomes nativeOutcome
    cases nativeOutcome
    rfl

lemma original_full_cleared_blocks (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState ×
      (History × (input.clearedDivisionCode physical (services := services)).Path))) :
    (((input.clearedDivisionCode physical).execute environment Reference state).block
      result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ paths : input.Outcome (services := services) 0 × input.Outcome (services := services) 1,
          ∑ outcome : Call.ResetOutcome (services := services) physical.frame,
            ∑ _ : Unit,
              if input.fullClearedRecord physical original paths outcome = result then
                input.fullClearedOperator physical environment Reference original paths outcome *
                  (state.block original).matrix *
                  (input.fullClearedOperator physical environment Reference original paths
                    outcome).conjTranspose
              else 0 := by
  refine (input.original_full_cleared_three_blocks physical environment
    Reference state result).trans ?_
  exact grouped_three_sandwich_blocks_apply state
    (fun original paths outcome (_ : Unit) =>
      input.fullClearedRecord physical (services := services) (History := History)
        original paths outcome)
    (fun original paths outcome (_ : Unit) =>
      input.fullClearedOperator physical (services := services) (History := History)
        environment Reference original paths outcome) result

end Query.Sparse.Inputs
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
