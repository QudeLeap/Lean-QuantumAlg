/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Work
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ResultReads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RecordKeys

/-! # The same paid retry bank and scopes preserve every old measured result cell -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Sampling Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma lifted_destination_avoids_lifted_read {kind : ProblemKind}
    {prior current : RuntimeCtx kind} {shape readShape : CShape}
    (lift : Transport prior current) (write : CWriteRef prior shape)
    (read : CWriteRef prior readShape) (free : write.key ∉
      (CInputRef.storage read.toCStorageRef).storageKeys) :
    (lift.liftWrite write).key ∉
      (CInputRef.storage (lift.liftWrite read).toCStorageRef).storageKeys := by
  rw [Transport.liftWrite_key, ← Transport.liftWrite_input, Transport.liftInput_storageKeys]
  exact free

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def retry_result_read (cell : BitPosition (scalarWidth + 4)) :
    CInputRef (RetryContext base capacity scalarWidth empty) (.finite 2) :=
  .storage (retryResult base capacity scalarWidth empty cell).toCStorageRef

private lemma retry_scratch_does_not_write_result (cell : BitPosition (scalarWidth + 4)) :
    (retryResetResult base capacity scalarWidth empty).key ∉
      (retry_result_read base capacity scalarWidth empty cell).storageKeys := by
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let moved := retryTransport base capacity scalarWidth empty
  let count := Nat.succ (Nat.mul 2 total)
  let first : Fin count := ⟨0, Nat.succ_pos _⟩
  let scratch := @MeasurementCells.reference .quantum ctx 2 count first
  let old := retainedWindowResults ctx total cell
  let free := retained_reset_scratch_avoids_result (ctx := ctx) total cell
  exact lifted_destination_avoids_lifted_read moved scratch old free

private def retry_scoped_result_read_free (index : WindowIndex (scalarWidth + 4))
    (cell : BitPosition (scalarWidth + 4)) :=
  let high := index.queryHighRemaining capacity
  let low := index.queryLowWidth capacity
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let table := terminalTableFrame (RetryContext base capacity scalarWidth empty) capacity high low
  let observed := retry_result_read base capacity scalarWidth empty cell
  PLift.up (feedback_scope_ports_free bank (table.2.transport.liftInput observed))

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
