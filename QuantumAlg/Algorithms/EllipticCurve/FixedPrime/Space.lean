/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Scoped.Preparation
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Layout.Qubit.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Trace.WireRetention
import all QuantumAlg.Core.Execution.Trace.AuxiliaryResident

/-! # Dimension counts of the retained fixed-prime window, including a short selector bank -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution ClassicalWorkspace
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Sampling.Recovery

noncomputable section

/-- Only a positive number of attempts needs the shared bank. -/
def qubits (w : Nat) : Nat → Nat
  | 0 => 0
  | _ + 1 => 3 * w + 6 * w.size + 32 + (15 - 2 * (w.size + 1))

variable (F : Field) (s rounds : Nat)

lemma dimensions (dimension : ℕ+) :
    (post F s rounds).residentSpace (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then qubits F.w rounds else 0 := by
  cases rounds with
  | zero =>
    rw [RuntimeCtx.residentSpace_quantumSystems, layout_dimensionCount_eq_count_wires]
    have none : (post F s 0).quantumLayout.wires = [] := rfl
    rw [none, qubits]
    split <;> rfl
  | succ later =>
    exact Scoped.output_dimensions (pre F s) F.w s (empty F s) dimension (encoding_width F.w)

/-- The resident peak is exact on every path. The same count suffices for auxiliary wires. -/
lemma quantum_peaks (path : (run F s rounds).code.Path) (dimension : ℕ+) :
    let code := (run F s rounds).code
    let count := if (2 : ℕ+) = dimension then qubits F.w rounds else 0
    code.peakResidentSpace path (.quantumSystems dimension) = count ∧
      code.peakAuxiliarySpace path (.quantumSystems dimension) ≤ count :=
  Scoped.quantum_peaks .empty (run F s rounds).code dimension (dimensions F s rounds dimension) path

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
