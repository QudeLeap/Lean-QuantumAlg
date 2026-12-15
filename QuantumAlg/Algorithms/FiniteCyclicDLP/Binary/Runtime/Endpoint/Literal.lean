/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Resources

/-! # The complete formal run is bounded by public geometry and the fixed service cardinality -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController ClassicalFiniteGroupOracle

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private def storedRoundSize : Nat :=
  ownedPreparationSize geometry + 14 +
    2 * QuantumFourierTransform.Native.inverseCodeSize geometry.phaseWidth +
    2 * (geometry.phaseWidth + geometry.phaseWidth) +
    8 * (2 * geometry.phaseWidth + geometry.orderWidth)

private def storedRecoverySize : Nat :=
  recoverSize (countBits geometry.orderWidth) (capacity geometry) geometry.phaseWidth
    (cardinality G)

/-- This budget counts the full stored program by public widths and service cardinality. -/
def literalBudget : Nat :=
  8 + 2 * measurements geometry (capacity geometry) + 2 * (resultShapes geometry).length +
    (controlShapes geometry ++ retryShapes geometry).length +
    d4ScopedSizeBound geometry (storedRoundSize geometry)
      (codeSizeLimit geometry.orderWidth geometry.phaseWidth) (storedRecoverySize geometry G)

private lemma actual_scope_limits (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum}
    (cells : Cells inner (controlShapes geometry ++ retryShapes geometry))
    (distinct : cells.Distinct) (lift : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    D4ScopedSizeLimits geometry G (scopedRoundsAt geometry G fits cells distinct lift same
      extension) (storedRoundSize geometry) (codeSizeLimit geometry.orderWidth geometry.phaseWidth)
      (storedRecoverySize geometry G) := by
  let scope := scopedRoundsAt geometry G fits cells distinct lift same extension
  change D4ScopedSizeLimits geometry G scope _ _ _
  have prepared : scope.preparation.size ≤ ownedPreparationSize geometry := by
    let retainedPrefix := RetainedCells.entryPrefix (measured geometry G) (resultShapes geometry) ++
      readoutPrefix geometry G (capacity geometry)
    let after := (inputContext geometry G).entries
    have owned : inner.entries = (ownedWorkspacePrefix extension ++ retainedPrefix) ++
        .ownedLayout ⟨3⟩ geometry.layout :: after :=
      extension.preservesEntry _ _ _ (result_entries geometry G)
    exact prepareOwned_size geometry G (ownedWorkspacePrefix extension ++ retainedPrefix) after ⟨3⟩
      owned scope.inputs.order fits
  refine ⟨?_, RetryController.into_size_le (model := geometry.model G) scope.inputs.order
    scope.retry,
    recover_size_le scope.inputs scope.reads (capacity geometry) scope.samples scope.output⟩
  intro slot
  have each := roundWithPreparation_size_le scope.preparation scope.same scope.qubits
    (List.ofFn (scope.readouts slot)) scope.reset (ownedPreparationSize geometry) prepared
  rw [List.length_ofFn, resident_qubitCount geometry scope.same] at each
  exact each

/-- The actual public executable satisfies its independently stated literal allowance. -/
lemma run_size_le (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    (run geometry G fits).code.size ≤ literalBudget geometry G := by
  exact canonicalCircuit_size_le geometry G fits (storedRoundSize geometry)
    (codeSizeLimit geometry.orderWidth geometry.phaseWidth) (storedRecoverySize geometry G)
    (actual_scope_limits geometry G fits)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
