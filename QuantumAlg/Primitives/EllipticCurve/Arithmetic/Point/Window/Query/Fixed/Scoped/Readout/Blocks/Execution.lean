/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Execution.Interpret
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Instrument
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Readout.Blocks.Original

/-! # Complete query execution formed from the original per-outcome operators -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion

open Execution
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private def executionFromCheckedBlocks {Label : Type} [Fintype Label] {R : Register}
    (actual : ExecutionState Label R) (matrix : Label → HilbertOperator R)
    (agrees : ∀ label, (actual.block label).matrix = matrix label) : ExecutionState Label R := by
  let block (label : Label) : DensityOperator R :=
    { matrix := matrix label
      positive := by
        rw [← agrees label]
        exact (actual.block label).positive
      trace_le_one := by
        rw [← agrees label]
        exact (actual.block label).trace_le_one }
  have same (label : Label) : block label = actual.block label :=
    DensityOperator.ext (agrees label).symm
  exact ⟨block, by simpa only [same] using actual.total_le_one⟩

private lemma executionFromCheckedBlocks_eq {Label : Type} [Fintype Label] {R : Register}
    (actual : ExecutionState Label R) (matrix : Label → HilbertOperator R)
    (agrees : ∀ label, (actual.block label).matrix = matrix label) :
    executionFromCheckedBlocks actual matrix agrees = actual :=
  ExecutionState.ext (fun label => DensityOperator.ext (agrees label).symm)

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
  {wordWidth lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
  (bank : OwnedBank ctx)
  (wholeBank : parameters.physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (parameters.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (parameters.parity index).key))
  (outputDistinct : Function.Injective (fun index => (parameters.output index).key))
  (outputSeparate : ∀ index, (parameters.output index).key ≠ parameters.mask.key)
  (body : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (environment : (Model (services := services)).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State ctx Reference (services.HiddenState × History))

private def originalQueryBlockMatrix
    (result : Store ctx × (services.HiddenState × (History ×
      Outcome (services := services) parameters))) :
    HilbertOperator (ctx.register.prod Reference) :=
  ∑ entry : Store ctx × (services.HiddenState × History), ∑ outcome,
    let restored := originalQueryRestoration parameters parityRoles environment entry.1 outcome
    if (restored.1, (entry.2.1, (entry.2.2, outcome))) = result then
      let matrix := originalQueryOperator parameters parityRoles body environment
        Reference entry.1 outcome
      matrix * (state.block entry).matrix * matrix.conjTranspose
    else 0

private def recordedScopedQueryOutput :
    State ctx Reference (services.HiddenState ×
      (History × Outcome (services := services) parameters)) :=
  let actual := scopedCircuit (services := services) parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate body
  (actual.execute environment Reference state).mapClassical
    (scopedReadoutRecord (services := services) (History := History) parameters bank wholeBank
      parityRoles parityDistinct outputDistinct outputSeparate body)

private lemma recordedScopedQuery_blocks (onto : Function.Surjective encoding.encode) :
    ∀ result,
      ((recordedScopedQueryOutput parameters bank wholeBank parityRoles parityDistinct
        outputDistinct outputSeparate body environment Reference state).block result).matrix =
      originalQueryBlockMatrix parameters parityRoles body environment Reference state result :=
  scoped_readout_blocks_original parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body environment onto Reference state

/-- Assemble the original returned Store and all original measured operators as one state map. -/
def originalScopedReadoutExecution (onto : Function.Surjective encoding.encode) :
    State ctx Reference (services.HiddenState ×
      (History × Outcome (services := services) parameters)) :=
  executionFromCheckedBlocks (recordedScopedQueryOutput parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate body environment Reference state)
    (originalQueryBlockMatrix parameters parityRoles body environment Reference state)
    (recordedScopedQuery_blocks parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate body environment Reference state onto)

/-- Each assembled block computes the original operator sum at that retained label. -/
lemma original_scoped_readout_execution_block (onto : Function.Surjective encoding.encode)
    (result : Store ctx × (services.HiddenState × (History ×
      Outcome (services := services) parameters))) :
    ((originalScopedReadoutExecution parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body environment Reference state onto).block result).matrix =
    originalQueryBlockMatrix parameters parityRoles body environment Reference state result :=
  rfl

/-- The real scoped query agrees with the original state map at every retained label. -/
lemma scoped_readout_eq_original_execution (onto : Function.Surjective encoding.encode) :
    recordedScopedQueryOutput parameters bank wholeBank parityRoles parityDistinct outputDistinct
      outputSeparate body environment Reference state =
    originalScopedReadoutExecution parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body environment Reference state onto :=
  (executionFromCheckedBlocks_eq _ _ (recordedScopedQuery_blocks parameters bank wholeBank
    parityRoles parityDistinct outputDistinct outputSeparate body environment Reference
    state onto)).symm

/-- Summing the complete original records preserves the incoming state's mass. -/
lemma original_scoped_readout_execution_mass (onto : Function.Surjective encoding.encode) :
    (originalScopedReadoutExecution parameters bank wholeBank parityRoles parityDistinct
      outputDistinct outputSeparate body environment Reference state onto).mass = state.mass := by
  rw [← scoped_readout_eq_original_execution parameters bank wholeBank parityRoles parityDistinct
    outputDistinct outputSeparate body environment Reference state onto]
  let actual := scopedCircuit (services := services) parameters bank wholeBank parityRoles
    parityDistinct outputDistinct outputSeparate body
  let record := scopedReadoutRecord (services := services) (History := History) parameters
    bank wholeBank parityRoles parityDistinct outputDistinct outputSeparate body
  exact ((actual.execute environment Reference state).mapClassical_mass record).trans
    (Circuit.execute_mass actual environment Reference state)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
