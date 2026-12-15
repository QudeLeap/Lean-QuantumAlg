/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.State
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Density
import all QuantumAlg.Core.Execution.Basis.Seeded

/-! # The same selected round reestablishes the required zero seed on its full reference -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))
    (environment : (geometry.model G).Environment)

/-- The actual physical reset leaves the same bank zero, regardless of the earlier actual path. -/
lemma round_seed_promise {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History)) :
    (StatePromise.pure (NormalizedVector.ket (R := ctx.register)
      ctx.quantumLayout.zeroLabel)).Holds
      (((roundWithPreparation prepare same qubits readouts scratch).execute
        environment Reference state).quantumMarginal.marginalLeft) := by
  let head := prepare.seq (queryCode (G := G) same)
  let fourier := fourierCode (G := G) same
  let measure := observeCode (geometry := geometry) (G := G) readouts
  let clear := clearCode (geometry := geometry) (G := G) qubits scratch
  let input := head.execute environment Reference state
  let transformed := fourier.execute environment Reference input
  let measured := measure.execute environment Reference transformed
  have headEquation := congrArg ExecutionState.quantumMarginal
    (Circuit.execute_seq environment head (fourier.seq (measure.seq clear)) state)
  have middleEquation := congrArg ExecutionState.quantumMarginal
    (Circuit.execute_seq environment fourier (measure.seq clear) input)
  have finalEquation := congrArg ExecutionState.quantumMarginal
    (Circuit.execute_seq environment measure clear transformed)
  simp only [State.mapHistory_quantumMarginal] at headEquation middleEquation finalEquation
  have density : ((roundWithPreparation prepare same qubits readouts scratch).execute
      environment Reference state).quantumMarginal =
      (clear.execute environment Reference measured).quantumMarginal :=
    headEquation.trans (middleEquation.trans finalEquation)
  rw [density]
  apply StatePromise.statePromise_pureKet_of_row_support
  intro row outside column
  rw [DensityOperator.marginalLeft_matrix]
  apply Finset.sum_eq_zero
  intro ref _
  have exactEntry := roundReset_complete_entry geometry qubits scratch
    (G := G) environment (measure.execute environment Reference
      (fourier.execute environment Reference (head.execute environment Reference state)))
    row column ref ref
  simp only [outside, false_and, ite_false] at exactEntry
  unfold clear clearCode measured
  exact exactEntry

/-- The next actual round can read the reused bank in every full positive Store. -/
lemma round_reference_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((geometry.model G).HiddenState × History)) :
    BasisSeeded.Holds ctx.quantumLayout.zeroLabel
      ((roundWithPreparation prepare same qubits readouts scratch).execute
        environment Reference state) :=
  Reusable.seeded_of_pure _ _ (round_seed_promise prepare same qubits readouts scratch environment
    state)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
