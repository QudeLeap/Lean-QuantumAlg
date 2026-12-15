/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Column.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Literal
import all QuantumAlg.Core.Execution.Instrument.Remap

/-! # Every actual arithmetic Kraus branch carries its full path into the common bank return -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

attribute [local instance] Classical.decEq

private structure MeasuredColumnBlocks (Original Returned Outcome : Type)
    [Fintype Original] [Fintype Returned] [Fintype Outcome] {R : Register}
    (source : ExecutionState Original R) where
  output : ExecutionState Returned R
  decide : DecidableEq Returned
  record : Original → Outcome → Returned
  operator : Original → Outcome → HilbertOperator R
  actual : ∀ result, (output.block result).matrix = ∑ original, ∑ outcome,
    @ite (HilbertOperator R) (record original outcome = result) (decide _ _)
      (operator original outcome * (source.block original).matrix *
        (operator original outcome).conjTranspose) 0

private lemma carry_common_column_blocks {Original Middle Returned Outcome : Type}
    [Fintype Original] [Fintype Middle] [Fintype Returned] [Fintype Outcome]
    {R : Register} (state : ExecutionState Original R) (middle : ExecutionState Middle R)
    (returned : ExecutionState Returned R) (record : Original → Outcome → Middle)
    (operator : Original → Outcome → HilbertOperator R) (update : Middle → Returned)
    {decision : DecidableEq Returned}
    (actual : returned = @ExecutionState.mapClassical Middle Returned _ _ R decision middle update)
    (blocks : ∀ result, (middle.block result).matrix =
      Inputs.pointRetainedKrausFiber record operator result
        (fun entry => (state.block entry).matrix))
    (result : Returned) :
    (returned.block result).matrix = ∑ original, ∑ outcome,
      @ite (HilbertOperator R) (update (record original outcome) = result)
        (decision _ _)
        (operator original outcome * (state.block original).matrix *
          (operator original outcome).conjTranspose) 0 := by
  rw [actual]
  apply @Instrument.mapClassical_retained_matrix Original Outcome Middle Returned
    _ _ _ _ (Classical.decEq Middle) decision R middle record (fun original outcome =>
      operator original outcome * (state.block original).matrix *
        (operator original outcome).conjTranspose)
  intro entry
  exact (blocks entry).trans (Inputs.pointRetainedKrausFiber_apply_decision
    record operator entry (fun original => (state.block original).matrix)
    (fun _ _ => inferInstance))

private def certified_measured_column_data {Original Middle Returned Outcome : Type}
    [Fintype Original] [Fintype Middle] [Fintype Returned] [Fintype Outcome]
    {R : Register} (state : ExecutionState Original R) (middle : ExecutionState Middle R)
    (returned : ExecutionState Returned R) (record : Original → Outcome → Middle)
    (operator : Original → Outcome → HilbertOperator R) (update : Middle → Returned)
    {decision : DecidableEq Returned}
    (actual : returned = @ExecutionState.mapClassical Middle Returned _ _ R decision middle update)
    (blocks : ∀ result, (middle.block result).matrix =
      Inputs.pointRetainedKrausFiber record operator result
        (fun entry => (state.block entry).matrix)) :
    { kernel : MeasuredColumnBlocks Original Returned Outcome state //
      kernel.record = (fun original outcome => update (record original outcome)) ∧
        kernel.operator = operator } :=
  ⟨{ output := returned
     decide := decision
     record original outcome := update (record original outcome)
     operator := operator
     actual := carry_common_column_blocks state middle returned record operator update actual
       blocks }, ⟨rfl, rfl⟩⟩

private def certified_measured_column {Original Middle Returned Outcome : Type}
    [Fintype Original] [Fintype Middle] [Fintype Returned] [Fintype Outcome]
    {R : Register} (state : ExecutionState Original R) (middle : ExecutionState Middle R)
    (returned : ExecutionState Returned R) (record : Original → Outcome → Middle)
    (operator : Original → Outcome → HilbertOperator R) (update : Middle → Returned)
    {decision : DecidableEq Returned}
    (actual : returned = @ExecutionState.mapClassical Middle Returned _ _ R decision middle update)
    (blocks : ∀ result, (middle.block result).matrix =
      Inputs.pointRetainedKrausFiber record operator result
        (fun entry => (state.block entry).matrix)) :
    MeasuredColumnBlocks Original Returned Outcome state :=
  (certified_measured_column_data state middle returned record operator update actual blocks).val

variable {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (column : WindowProgramData params capacity high low ctx bounded)
  {services : ClassicalOracleModel}

private def columnPointRecord {History : Type} :=
  literalPointRecord column.physical column.source
    (services := services) (History := History × Unit)

private def commonColumnReturn {History : Type}
    (entry : Store ctx × (services.HiddenState × ((History × Unit) ×
      (column.completePointCode (services := services)).Path))) :=
  let paths := column.complete_point_after_h_paths services
  let back := WindowProgramData.historyBack (Hidden := services.HiddenState)
    (History := History × Unit) paths
  (entry.1, afterHPathHistory column (back.symm entry.2))

private def common_column_recorded_data
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit))) :=
  let middle := (column.completePointCode (services := services)).execute
    environment Reference rotated
  let record := columnPointRecord column (services := services) (History := History)
  let operator := literalPointOperator column.physical column.source environment Reference
    (services := services) (History := History × Unit)
  let blocks := Inputs.point_complete_code_blocks column.physical column.source environment
    Reference rotated
  let update := commonColumnReturn column (services := services) (History := History)
  let actual := (common_column_finish_literal column environment Reference rotated).down
  certified_measured_column_data rotated middle
    (finishCommonColumn column environment Reference rotated) record operator update actual blocks

private def common_column_recorded_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit))) :=
  (common_column_recorded_data column environment Reference rotated).val

private lemma common_column_recorded_output
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit))) :
    (common_column_recorded_blocks column environment Reference rotated).output =
      finishCommonColumn column environment Reference rotated := rfl

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
