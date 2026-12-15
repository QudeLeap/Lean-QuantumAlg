/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Paid.Row.Action
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Head.Marked
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Paired.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.RowAdmission
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source

/-! # The table predicate on the exact paid row record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def retry_native_paid_value_on_table {ctx : RuntimeCtx .quantum}
    {width length : Nat} (table : TableFrame ctx width length)
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (row : ClassicalAlgorithms.EllipticCurve.Point curve) (paid : Store ctx) : Prop :=
  @TableFrame.TableValue .quantum ctx width length curve table row paid

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

private def retry_native_paid_table_at_cut (position : ChronologicalPosition scalarWidth)
    (witness : Input.Witness capacity scalarWidth) :=
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := @retry_affine_bank base capacity scalarWidth empty params within odd
    nontrivial position
  let column := bankTerminalColumnData bank
  let atTable := retry_native_paid_value_on_table column.table
  let curve : ClassicalAlgorithms.EllipticCurve.CurveSpec capacity := witness.curve
  let row := @Window.Source.signedRowPoint capacity scalarWidth count witness
    (@chronologicalSecond scalarWidth position) (@chronologicalTableIndex scalarWidth position)
  atTable curve row

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : RetryPairedWindowClear base capacity scalarWidth empty params within odd nontrivial
    data.position services Reference state)
  (external : Reference.Index)
  (entry : PaidHeadInputRecord (RetryContext base capacity scalarWidth empty) services History)

private def RetryNativePaidHeadTable : Prop :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let position := data.position
  let atCut := @retry_native_paid_table_at_cut base capacity scalarWidth empty params within odd
    nontrivial position witness
  let paid := @retry_actual_head_store base capacity scalarWidth empty params within odd
    nontrivial services environment Reference data History historyFinite state clear entry
  atCut paid

private lemma retry_native_paid_head_table_at_entry
    (free : RetryHeadDivisionReadFree base capacity scalarWidth empty params within odd
      nontrivial data.position)
    (allowed : RetryEntryLegal base capacity scalarWidth empty params within odd nontrivial
      services data entry) :
    @RetryNativePaidHeadTable base capacity scalarWidth empty params within odd nontrivial
      services environment Reference data History historyFinite state clear entry := by
  let paid := @recorded_retry_head_row base capacity scalarWidth empty params within odd
    nontrivial data services environment Reference History historyFinite state clear free entry
  exact (paid allowed).down

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
