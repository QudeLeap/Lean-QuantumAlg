/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Query.Limit
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Arithmetic
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Query
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Children
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Query
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Size
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs

/-! # The selected native body counts both enables and each physical placement -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit EncodedBit.WindowLookup.RuntimeTable.FixedInsertion
open Arithmetic.Point.Window
open Arithmetic.Point.Window.Query.Sparse Arithmetic.Point.Window.Query.Sparse.Source

noncomputable section

private lemma p256_query_column_time (within : Arithmetic.Sparse.width SparseInstance.parameters ≤
    256) (occurrence : Fin 6) :
    columnTime SparseInstance.parameters within occurrence =
      Cost.columnTimeCount addition (decide (occurrence.val = 3)) := by
  unfold columnTime
  split_ifs with selected
  · simpa only [selected, decide_true] using
      Cost.exceptional_time_count addition addition_cost _ _ _ _
  · simpa only [selected, decide_false] using Cost.ordinary_time_count addition addition_cost _ _

private lemma p256_query_column_time_le
    (within : Arithmetic.Sparse.width SparseInstance.parameters ≤ 256) (occurrence : Fin 6) :
    columnTime SparseInstance.parameters within occurrence ≤ 52860 := by
  rw [p256_query_column_time]
  cases decide (occurrence.val = 3) <;> decide

-- This bound also applies to arbitrary source records outside the scoped bank.
private lemma p256_native_query_static_size_le
    {ctx : RuntimeCtx .quantum} (source : Inputs 256 ctx)
    (within : Arithmetic.Sparse.width SparseInstance.parameters ≤ 256) (occurrence : Fin 6) :
    (source.body SparseInstance.parameters within occurrence).size ≤ 106277 := by
  rw [native_query_body_static_size]
  obtain ⟨enable, clear⟩ := enable_program_size_bound 256 source.stream (queryWidth source)
    source.bounded
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left enable 7)
    (Nat.mul_le_mul_left 2 (p256_query_column_time_le within occurrence))) clear

private lemma p256_source_query_height {ctx : RuntimeCtx .quantum} (source : Inputs 256 ctx)
    (occurrence : Fin 6) : (source.parameters occurrence).height = 8 := rfl

private lemma p256_scoped_query_numeric_size_le
    {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
    (data : WindowProgramData SparseInstance.parameters 256 high low ctx bounded)
    (wires : (QubitLayout.canonical (encoding 256).width).toQuantum.wires =
      data.physical.bank.layout.wires)
    (roles : ∀ position, (data.feedback.parity position).role = .workspace)
    (services : ClassicalOracleModel) (occurrence : Fin 6) :
    (data.physicalScopedQuery wires roles services occurrence).size ≤
      p256ScopedQuerySize data.source.highRemaining data.source.lowWidth := by
  refine (physical_query_size_le data wires roles services occurrence).trans ?_
  exact Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (p256_query_column_time_le data.physical.within occurrence)) 557)
    (259 + fixedPartSize 256 low high 8)

variable {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData SparseInstance.parameters 256 high low ctx bounded)
  (wires : (QubitLayout.canonical (Arithmetic.Point.Window.encoding 256).width).toQuantum.wires =
    data.physical.bank.layout.wires)
  (roles : ∀ position, (data.feedback.parity position).role = .workspace)
  (services : ClassicalOracleModel)

private lemma p256_scoped_query_literal_size_le (occurrence : Fin 6) :
    (data.physicalScopedQuery wires roles services occurrence).size ≤ 17859415929 :=
  (p256_scoped_query_numeric_size_le data wires roles services occurrence).trans
    (scoped_query_closed_size data.source.highRemaining data.source.lowWidth
      data.source.bounded data.source.fits)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
