/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Children
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Seed
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Size.Square
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Physical

/-! # Static syntax of the non-lookup part of any six-query point update -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution Arithmetic.Point Query.Sparse.Source

noncomputable section

def nonQuerySize (division multiplication square normal reflection : Nat) : Nat :=
  let controls := 3 * (278 + 278) + ((1 + (2 + normal)) + (1 + (2 + normal)))
  ((57 + 38) + controls) + (((1 + division) + (1 + multiplication)) +
    ((1 + square) + (1 + (2 + reflection))))

private lemma non_query_size_of_child_bounds
    (child : NonQueryChildSizes) {d m q n r : Nat}
    (seed : child.seed ≤ 57) (unseed : child.unseed ≤ 38)
    (enable : child.enable ≤ 278) (clear : child.clearEnable ≤ 278)
    (division : child.division ≤ 1 + d)
    (multiply : child.multiplication ≤ 1 + m)
    (square : child.subtractSquare ≤ 1 + q)
    (normal : child.normal ≤ 1 + (2 + n)) (clearNormal : child.clearNormal ≤ 1 + (2 + n))
    (reflect : child.reflect ≤ 1 + (2 + r)) :
    child.total ≤ nonQuerySize d m q n r := by
  let preparation := Nat.add_le_add seed unseed
  let enables := Nat.mul_le_mul_left 3 (Nat.add_le_add enable clear)
  let modes := Nat.add_le_add normal clearNormal
  let controls := Nat.add_le_add enables modes
  let calls := Nat.add_le_add division multiply
  let updates := Nat.add_le_add square reflect
  exact Nat.add_le_add (Nat.add_le_add preparation controls) (Nat.add_le_add calls updates)

variable {params : Arithmetic.Sparse.Parameters} {w : Nat}

private lemma native_size_le_of_body {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params w ctx)
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding w).width).toQuantum)
    {budget : Nat} (bound : program.size ≤ budget) :
    (physical.native (services := services) program).size ≤ 2 + budget :=
  (Call.Sparse.Parameters.native_size physical program).le.trans (Nat.add_le_add_left bound 2)

variable {ctx : RuntimeCtx .quantum} {high low : Nat} {bounded : high + low ≤ 15}
  (data : WindowProgramData params w high low ctx bounded) (services : ClassicalOracleModel)

lemma non_query_static_le
    (query : Fin 6 → Circuit (Call.Control.model services) ctx ctx true)
    (reflection : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (encoding w).width).toQuantum)
    {d m q n r : Nat}
    (divide : (data.physical.code (services := services) .division).size ≤ d)
    (multiply : (data.physical.code (services := services) .multiplication).size ≤ m)
    (square : (Query.Sparse.SubtractSquare.code (services := services) data.physical).size ≤ q)
    (mode : normalSize w ≤ n) (reflect : reflection.size ≤ r) :
    (non_query_child_sizes (data.scopedChainChildrenWith query
      (data.physical.native reflection))).total ≤ nonQuerySize d m q n r := by
  let physical := data.physical
  let child := data.scopedChainChildrenWith query (data.physical.native reflection)
  obtain ⟨enable, clear⟩ :=
    enable_program_size_bound w physical.stream physical.width physical.widthBound
  obtain ⟨normal, clearNormal⟩ := normal_program_size w
  refine non_query_size_of_child_bounds (non_query_child_sizes child) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Nat.add_le_add_left (shared_seed_static_le data (services := services)) 1
  · exact Nat.add_le_add_left (shared_unseed_static_le data (services := services)) 1
  · exact Nat.add_le_add_left (native_size_le_of_body physical _ enable) 1
  · exact Nat.add_le_add_left (native_size_le_of_body physical _ clear) 1
  · exact Nat.add_le_add_left divide 1
  · exact Nat.add_le_add_left multiply 1
  · exact Nat.add_le_add_left square 1
  · exact Nat.add_le_add_left (native_size_le_of_body physical _ (normal.le.trans mode)) 1
  · exact Nat.add_le_add_left (native_size_le_of_body physical _ (clearNormal.le.trans mode)) 1
  · exact Nat.add_le_add_left (native_size_le_of_body physical _ reflect) 1

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
