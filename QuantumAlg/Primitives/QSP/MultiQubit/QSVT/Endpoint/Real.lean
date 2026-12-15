/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Real
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Real
import all QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Real
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Real
import all QuantumAlg.Core.Base.Accounting.Space.Uniform
import all QuantumAlg.Components.Gates.Toffoli.Refinement.Resources
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Endpoint.MaskCounts
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Counts
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Resources

/-!
# Complete matching-parity Hermitian polynomial transformation

The full target is determined by pure phase synthesis, mathematical boundary
Hadamards and ancilla reassociation. The original polynomial block and all native
coordinate bounds remain independent construction theorems
[GSLW19, BlockHam.tex:851].
-/

namespace QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianRealParity
noncomputable section

/-- **Input.** A supplied owned register of m+1 block ancillas and n system qubits.
**Output.** The full mathematical unitary selected from the real polynomial phase certificate.
**Resource budget.** Degree/width native budget, m+n+1 live qubits, and
15 ((40 m+4) L+2) abstract depth, including source queries.
Static size is at most 2 + (if L=0 then 1 else 30 (5+(80m+13)L)).
**Success.** Exact action on arbitrary joint inputs and external references.
**Source.** Real matching-parity transformation [GSLW19, BlockHam.tex:851]. -/
@[expose]
public def problem (m n : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P) :
    Problem (.quantum AlgorithmGate.model (UnitarySource.model (m + n) false true false))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout ((1 + m) + n)))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout ((1 + m) + n))) .unit
        where
  Witness := UnitaryOperator (Qubits (m + n)) × HilbertOperator (Qubits n)
  valid := fun environment witness _ =>
    environment.quantum = UnitarySource.interpretation witness.1 false true false ∧
      ExactBlockEncoding m n witness.1 witness.2 ∧ witness.2.IsHermitian
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ witness => [StateRequirement.unitary
    (UnitaryExecution.Owned.target (UnitaryExecution.Owned.Binary.physicalTarget
      (Execution.Selected.realTarget witness.1 source)))]
  resources :=
    { events :=
        let executionModel : ExecutionModel :=
          .quantum AlgorithmGate.model (UnitarySource.model (m + n) false true false)
        let one : Resource.Event executionModel → _ :=
          fun event => ResourcePool.singleton event
        let nativeMask := fun width =>
          let count := if width = 2 then 1 else if width = 3 then 4 else if width = 4 then 10
            else if 5 ≤ width then 8 * (width - 3) else 0
          (2 * width) • one (.gate .singleQubit) +
            (if width = 0 then one (.gate .singleQubit)
            else if width = 1 then one (.gate .cnot)
            else count • (9 • one (.gate .singleQubit) + 6 • one (.gate .cnot)))
        let phase :=
          if n = 0 then
            if m = 0 then one (.gate .singleQubit)
            else 4 • nativeMask (m - 1) + 9 • one (.gate .singleQubit) + 2 • one (.gate .cnot)
          else 2 • nativeMask m + one (.gate .singleQubit)
        if L = 0 then one (.gate .singleQubit)
        else ((L + 1) / 2) • one (.oracle .ordinary) + (L / 2) • one (.oracle .inverse) +
          L • phase + 2 • one (.gate .singleQubit)
      resident := SpacePool.ofCounts [(.quantumSystems 2, (1 + m) + n)]
      auxiliary := SpacePool.ofCounts [(.quantumSystems 2, (1 + m) + n)]
      codeSize := 2 + (if L = 0 then 1 else 30 * (5 + (80 * m + 13) * L)) }
  quantumTimeLimit := 15 * ((40 * m + 4) * L + 2)

private lemma layoutSpace (width : Nat) :
    SpacePool.ofQuantumLayout (UnitaryExecution.Owned.Binary.layout width) =
      SpacePool.ofCounts [(.quantumSystems 2, width)] :=
  SpacePool.spacePool_ofQuantumLayout_uniform_eq_ofCounts width 2 Fin.val Fin.val_injective

open Gate.Toffoli in
/-- The literal budget retains every original native coordinate after Toffoli expansion. -/
private lemma literalEvents (m n : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P) :
    (problem m n source).resources.events = Execution.realBudget m n L := by
  classical
  cases L with
  | zero => rfl
  | succ l =>
      cases n <;> cases m <;>
        simp only [problem, Execution.realBudget, Nat.succ_ne_zero, Nat.succ_sub_one,
          ↓reduceIte, KnownZero.Total.budget,
          KnownZero.Total.eventPool, KnownZero.Total.phaseBudget,
          map_add, map_nsmul, expandedBudget_singleton, replaceEvent,
          expandedMaskBudget_eq, maskNativeLiterals, maskToffolis]

private lemma word_solves (m n : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P)
    (word : UnitaryCircuit AlgorithmGate.model (UnitarySource.model (m + n) false true false)
      (UnitaryExecution.Owned.Binary.layout ((1 + m) + n)))
    (matrix : ∀ (U : UnitaryOperator (Qubits (m + n))) (A : HilbertOperator (Qubits n)),
      ExactBlockEncoding m n U A → A.IsHermitian →
      word.binaryMatrix (UnitarySource.interpretation U false true false) =
        Execution.Selected.realTarget U source)
    (cost : word.eventCost = Execution.realBudget m n L)
    (depth : word.evaluatedEventDepth (fun _ => 1) ≤ 15 * ((40 * m + 4) * L + 2))
    (staticSize : word.size ≤ (if L = 0 then 1 else 30 * (5 + (80 * m + 13) * L))) :
    Algorithm.Solves (UnitaryExecution.Owned.Binary.algorithm word) (problem m n source) := by
  have actual := UnitaryExecution.Owned.Binary.main (fun environment
    => word.binaryMatrix environment)
    (Execution.realBudget m n L) (15 * ((40 * m + 4) * L + 2))
    (2 + (if L = 0 then 1 else 30 * (5 + (80 * m + 13) * L))) word
    (fun _ => rfl) (le_of_eq cost) depth (by omega)
  constructor
  · intro environment witness Reference input _valid _initialized
    exact actual.success environment () Reference input trivial trivial
  · intro environment witness Reference input valid _initialized requirement present
    apply actual.states environment () Reference input trivial trivial requirement
    change requirement ∈ [StateRequirement.unitary (UnitaryExecution.Owned.target
      (UnitaryExecution.Owned.Binary.physicalTarget (word.binaryMatrix environment.quantum)))]
    change environment.quantum = UnitarySource.interpretation witness.1 false true false ∧
      ExactBlockEncoding m n witness.1 witness.2 ∧ witness.2.IsHermitian at valid
    rw [valid.1, matrix witness.1 witness.2 valid.2.1 valid.2.2]
    exact present
  · intro environment witness Reference input _valid _initialized
    exact actual.borrowed environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    rw [literalEvents]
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
public theorem main (m n : Nat) {L : Nat} {P : Polynomial ℝ}
    (source : ReflectionQSPPhaseSynthesis.RealBoundedMatchingParity L P) :
    ∃ candidate : Algorithm _ _ _ .unit, candidate.Solves (problem m n source) := by
  obtain ⟨word, semantic, cost, depth, _, _, staticSize⟩ :=
    Execution.Selected.exists_real_target_execution_with_size m n source
  refine ⟨UnitaryExecution.Owned.Binary.algorithm word, ?_⟩
  exact word_solves m n source word
    (fun U A encoding hermitian => (semantic U A encoding hermitian).1) cost depth staticSize

end
end QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianRealParity
