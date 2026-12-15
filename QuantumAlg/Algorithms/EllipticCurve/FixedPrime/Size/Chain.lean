/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Arithmetic
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.NonQuery
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Query
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Resources

/-! # All six placed queries and the common update on the same window bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution Query.Sparse.Source

noncomputable section

variable (params : Arithmetic.Sparse.Parameters) {w : Nat}
  (within : Arithmetic.Sparse.width params ≤ w)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

def pointUpdateSize : Nat :=
  let call := Call.generatedSize params w nontrivial odd
  let square := 4 * Arithmetic.Sparse.width params +
    2 * Query.Sparse.SubtractSquare.squareForwardSize params odd + 7
  let reflection := 2 * Reflection.Sparse.fastTime params within + 3
  nonQuerySize (call .division) (call .multiplication) square (normalSize w) reflection

private def sixQueries (charge : Fin 6 → Nat) : Nat :=
  charge 0 + charge 1 + charge 2 + charge 3 + charge 4 + charge 5

def chainSize (high low : Nat) : Nat :=
  19 + sixQueries (querySize params within high low) + pointUpdateSize params within odd nontrivial

private lemma six_bounds {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (query : Fin 6 → Circuit model ctx ctx true) (charge : Fin 6 → Nat)
    (bounded : ∀ i, (query i).size ≤ charge i) :
    six_scoped_query_sizes query ≤ sixQueries charge :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (bounded 0) (bounded 1))
      (bounded 2)) (bounded 3)) (bounded 4)) (bounded 5)

variable {params : Arithmetic.Sparse.Parameters} {ctx : RuntimeCtx .quantum}
  {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData params w high low ctx bounded)
  (services : ClassicalOracleModel)

private lemma update_size_le (query : Fin 6 → Circuit (Call.Control.model services) ctx ctx true) :
    let physical := data.physical
    let reflection := Reflection.Sparse.fastProgram params physical.within
    (non_query_child_sizes (data.scopedChainChildrenWith query
      (physical.native reflection))).total ≤
        pointUpdateSize params physical.within physical.odd physical.nontrivial :=
  non_query_static_le data services query
    (Reflection.Sparse.fastProgram params data.physical.within)
    (Call.generated_size_le data.physical (services := services) .division)
    (Call.generated_size_le data.physical (services := services) .multiplication)
    (Query.Sparse.SubtractSquare.square_code_size_le data.physical (services := services))
    (Nat.le_refl _) (Reflection.Sparse.fastProgram_size params data.physical.within).le

lemma chain_size_le
    (wires : (QubitLayout.canonical (encoding w).width).toQuantum.wires =
      data.physical.bank.layout.wires)
    (roles : ∀ i, (data.feedback.parity i).role = .workspace) :
    let physical := data.physical
    let reflection := Reflection.Sparse.fastProgram params physical.within
    (data.physicalScopedChain wires roles services reflection).size ≤
      chainSize params physical.within physical.odd physical.nontrivial high low := by
  let query := data.physicalScopedQuery wires roles services
  let reflection := Reflection.Sparse.fastProgram params data.physical.within
  let child := data.scopedChainChildrenWith query (data.physical.native reflection)
  have queries := six_bounds query (querySize params data.physical.within high low)
    (physical_query_size_le data wires roles services)
  exact (chain_static_size child).le.trans
    (Nat.add_le_add (Nat.add_le_add_left queries 19) (update_size_le data services query))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
