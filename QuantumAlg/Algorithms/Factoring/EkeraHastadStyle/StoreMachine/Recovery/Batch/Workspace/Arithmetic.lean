/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Workspace.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Prefix.Layout
import all QuantumAlg.Components.Classical.NumberTheory.Nat.Sqrt.Layout
import all QuantumAlg.Util.RSA.ShortLog.Widths

/-! # Literal simultaneous allocation shared by both native factoring implementations -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryWorkspace

/-- The complete lattice pair, widened quadratic guard and terminal allocation. -/
def literalAllocationBits (q first ell wide : Nat) : Nat :=
  let measured := first + ell
  let center := wide + 1
  let discriminant := center + center
  let factor := center + 1
  let pair := 104 * wide + 5 * q + 4 * measured + 2 * first + 2 * ell + 33
  let quadratic := 5 * discriminant + 7 * factor + center + 8 * discriminant + 10
  2 * factor + q + 3 + pair + quadratic

private lemma allocationBits_eq_structural (N : Nat) :
    allocationBits N = literalAllocationBits (modulusBits N)
      (tradeoffBits N + shortLogBits N) (tradeoffBits N) (LatticeWideLllMachine.Width N) := by
  simp only [allocationBits, LatticePairRecoveryWorkspace.allocationBits,
    QuadraticScratchLayout.allocationBits, literalAllocationBits,
    ClassicalRoutines.NumberTheory.NatSqrt.workWidth, QuadraticPrefix.discriminantWidth,
    QuadraticPrefix.centerWidth]
  rfl

/-- The same native allocation is expressible without helper-defined width or space pools. -/
lemma allocationBits_eq_literal (N : Nat) :
    let q : Nat := Nat.clog 2 N
    let m : Nat := q / 2 + 1
    let ell : Nat := (m + 1) / 2
    let wide : Nat := 2 * (2 ^ 20 * (Nat.size N + ell + m + 1)) + 2
    allocationBits N = literalAllocationBits q (ell + m) ell wide := by
  rw [allocationBits_eq_structural]
  change literalAllocationBits _ _ _
    (RSA.ShortLogWidths.coordinateWidth N (shortLogBits N) (tradeoffBits N)) = _
  unfold RSA.ShortLogWidths.coordinateWidth RSA.ShortLogWidths.operandWidthBound
    RSA.ShortLogWidths.inputBitWidth RSA.shortLogRecoveryInputBits
  rfl

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryWorkspace
