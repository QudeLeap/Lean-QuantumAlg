/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Blocks

/-! # Both actual complete sparse arithmetic calls preserve lifted caller reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset
open Query.Sparse.Sequence.BankScopeProgramData

noncomputable section

attribute [local irreducible] Call.Record.stageCompleteRecord Call.Record.stageOperator

private lemma sparse_arithmetic_preserves_reads
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (kind : Call.Kind)
    {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment)
    {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)
    (outputFree : ∀ index, (physical.results.output index).key ∉ read.storageKeys)
    (maskFree : physical.results.mask.key ∉ read.storageKeys)
    (scratchFree : physical.scratch.key ∉ read.storageKeys)
    (scratchMask : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    : CircuitReadSupport environment read valid (physical.code (services := services) kind) := by
  intro Reference History _ state supported
  let code := physical.code (services := services) kind
  let final := code.execute environment Reference state
  let head := Call.Sparse.Blocks.head (services := services) physical kind
  let tail := Call.Sparse.Blocks.last (services := services) physical kind
  let record := Call.Record.stageCompleteRecord physical.frame head tail
    (physical.beforeRecord kind) (physical.tailRecord kind) (History := History)
  let operator := Call.Record.stageOperator physical.frame head (physical.beforeRecord kind)
    (physical.beforeOperator kind environment) (physical.tailOperator kind environment)
    environment Reference (History := History)
  have formula (result : Call.Sparse.Blocks.Returned (services := services)
      physical kind History) :=
    Call.Sparse.Blocks.actual_code_blocks physical scratchMask kind environment Reference state
      result
  refine recorded_matrices_read_support read valid state final record operator ?_ ?_ supported
  · intro result
    dsimp only [recordedReadoutMatrices]
    exact (formula result).trans (Execution.sum_condition_decisions _ _ _ _)
  · intro original outcome
    exact physical.completeRecord_read read outputFree maskFree scratchFree kind original outcome

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
