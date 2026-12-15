/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Projected
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Core.Base.Accounting.Space.Uniform
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Native.Balanced
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Projected
import all QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Projected

/-!
# Complete projected singular-value transformation

Pure polynomial synthesis specifies the complete balanced target independently.
The granted source and projector queries realize that target on every joint
input, with the source polynomial block and exact occurrence counts proved in
the supporting construction [GSLW19, BlockHam.tex:747-887].
-/

namespace QuantumAlg.QSP.MultiQubit.QSVT.Witness.Projected
noncomputable section

/-- **Input.** One supplied owned phase qubit and the original N signal qubits.
**Output.** The full mathematical balanced unitary selected by polynomial phase synthesis.
**Resource budget.** Static size is at most 3+9L. Independent degree-indexed
source/projector query and rotation
budget, N+1 live qubits, and abstract depth at most 4 L+1.
**Success.** Exact full joint-state action with every external reference retained.
**Source.** Projected real singular-value transformation [GSLW19, BlockHam.tex:851]. -/
@[expose]
public def problem (N : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P) :
    Problem (.quantum AlgorithmGate.model (ProjectedSignal.model N))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout (1 + N)))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout (1 + N))) .unit where
  Witness := UnitaryOperator (Qubits N) × OrthogonalProjector N × OrthogonalProjector N
  valid := fun environment witness _ =>
    environment.quantum = ProjectedSignal.interpretation witness.1 witness.2.1 witness.2.2
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ witness => [StateRequirement.unitary
    (UnitaryExecution.Owned.target (UnitaryExecution.Owned.Binary.physicalTarget
      (Execution.Selected.projectedTarget witness.1 witness.2.1 witness.2.2 source)))]
  resources :=
    { events := if L = 0 then
        ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
          (.gate .singleQubit)
      else
        ((L + 1) / 2) •
          ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
            (.oracle (.source .ordinary)) +
        (L / 2) •
          ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
            (.oracle (.source .inverse)) +
        L • ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
          (.oracle .leftNot) +
        L • ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
          (.oracle .rightNot) +
        L • ResourcePool.singleton (model := .quantum AlgorithmGate.model (ProjectedSignal.model N))
          (.gate .singleQubit)
      resident := SpacePool.ofCounts [(.quantumSystems 2, 1 + N)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, 1 + N)]
      codeSize := 3 + 9 * L }
  quantumTimeLimit := 4 * L + 1

private lemma layoutSpace (N : Nat) :
    SpacePool.ofQuantumLayout (UnitaryExecution.Owned.Binary.layout (1 + N)) =
      SpacePool.ofCounts [(.quantumSystems 2, 1 + N)] :=
  SpacePool.spacePool_ofQuantumLayout_uniform_eq_ofCounts (1 + N) 2 Fin.val Fin.val_injective

private lemma word_solves (N : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P)
    (word : UnitaryCircuit AlgorithmGate.model (ProjectedSignal.model N)
      (UnitaryExecution.Owned.Binary.layout (1 + N)))
    (matrix : ∀ (U : UnitaryOperator (Qubits N)) (left right : OrthogonalProjector N),
      word.binaryMatrix (ProjectedSignal.interpretation U left right) =
        Execution.Selected.projectedTarget U left right source)
    (cost : word.eventCost = Execution.projectedBudget N L)
    (depth : word.evaluatedEventDepth (fun _ => 1) ≤ 4 * L + 1)
    (staticSize : word.size = 1 + 9 * L) :
    Algorithm.Solves (UnitaryExecution.Owned.Binary.algorithm word) (problem N source) := by
  have actual := UnitaryExecution.Owned.Binary.main (fun environment
    => word.binaryMatrix environment)
    (Execution.projectedBudget N L) (4 * L + 1) (3 + 9 * L) word
    (fun _ => rfl) (le_of_eq cost) depth (by omega)
  constructor
  · intro environment witness Reference input _valid _initialized
    exact actual.success environment () Reference input trivial trivial
  · intro environment witness Reference input valid _initialized requirement present
    apply actual.states environment () Reference input trivial trivial requirement
    change requirement ∈ [StateRequirement.unitary (UnitaryExecution.Owned.target
      (UnitaryExecution.Owned.Binary.physicalTarget (word.binaryMatrix environment.quantum)))]
    change environment.quantum =
      ProjectedSignal.interpretation witness.1 witness.2.1 witness.2.2 at valid
    rw [valid, matrix]
    exact present
  · intro environment witness Reference input _valid _initialized
    exact actual.borrowed environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    exact actual.events environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    simpa only [problem, UnitaryExecution.Owned.Binary.problem,
      UnitaryExecution.Owned.problem, UnitaryExecution.problem, layoutSpace] using
      actual.resident environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    simpa only [problem, UnitaryExecution.Owned.Binary.problem,
      UnitaryExecution.Owned.problem, UnitaryExecution.problem, layoutSpace] using
      actual.auxiliary environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    exact actual.time environment () Reference input trivial trivial
  · exact actual.codeSize

/-- Public polynomial data fixes one exact execution for every admitted source interpretation. -/
@[entrypoint family:=[P]]
public theorem main (N : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P) :
    ∃ candidate : Algorithm _ _ _ .unit, candidate.Solves (problem N source) := by
  obtain ⟨word, semantic, cost, depth, staticSize⟩ :=
    Execution.Selected.exists_projected_target_execution_with_size N source
  refine ⟨UnitaryExecution.Owned.Binary.algorithm word, ?_⟩
  exact word_solves N source word (fun U left right => (semantic U left right).1)
    cost depth staticSize

end
end QuantumAlg.QSP.MultiQubit.QSVT.Witness.Projected
