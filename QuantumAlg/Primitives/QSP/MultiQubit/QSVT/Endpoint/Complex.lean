/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Complex
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Complex
import all QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Complex
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Selected.Complex
import all QuantumAlg.Core.Base.Accounting.Space.Uniform
import all QuantumAlg.Components.Gates.Toffoli.Refinement.Resources
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Endpoint.MaskCounts
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Four.Execution
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Four.Unmatched.Resources
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Four.Resources

/-!
# Complete complex Hermitian polynomial transformation

Mathematical synthesis fixes the four phase branches and their full unitary
before execution. The width is m+1 at degree zero and m+3 otherwise. The original
normalization-four block and native coordinate bounds remain independent
construction theorems [GSLW19, BlockHam.tex:1938].
-/

namespace QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianComplex
noncomputable section

/-- **Input.** The supplied owned source/system register and one or three transformation ancillas.
**Output.** The independently selected full four-branch mathematical unitary.
**Resource budget.** Degree/width native budget, m+n+(if L=0 then 1 else 3) live qubits,
and 15 ((40 m+21) L+20) abstract depth, including source queries.
Static size is at most 2 + (if L=0 then 1 else 30 (50+(80m+80)L)).
**Success.** Exact action on arbitrary joint inputs and external references.
**Source.** Complex polynomial transformation [GSLW19, BlockHam.tex:1938]. -/
@[expose]
public def problem (m n : Nat) {L : Nat}
    (P : Polynomial ℂ) (degree : P.natDegree ≤ L)
    (bounded : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Complex.normSq (P.eval (x : ℂ)) ≤ 1) :
    Problem (.quantum AlgorithmGate.model (UnitarySource.model (m + n) true true false))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout
        (Execution.Selected.complexAncillas m L + n)))
      (UnitaryExecution.Owned.context (UnitaryExecution.Owned.Binary.layout
        (Execution.Selected.complexAncillas m L + n))) .unit where
  Witness := UnitaryOperator (Qubits (m + n)) × HilbertOperator (Qubits n)
  valid := fun environment witness _ =>
    environment.quantum = UnitarySource.interpretation witness.1 true true false ∧
      ExactBlockEncoding m n witness.1 witness.2 ∧ witness.2.IsHermitian
  initialization := fun _ _ _ => True
  accepts := fun _ _ _ _ => True
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ witness => [StateRequirement.unitary
    (UnitaryExecution.Owned.target (UnitaryExecution.Owned.Binary.physicalTarget
      (Execution.Selected.complexTarget witness.1 P degree bounded)))]
  resources :=
    { events :=
        let executionModel : ExecutionModel :=
          .quantum AlgorithmGate.model (UnitarySource.model (m + n) true true false)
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
            if m = 0 then 4 • one (.gate .singleQubit) + 6 • one (.gate .cnot)
            else 4 • nativeMask (m - 1) + 24 • one (.gate .singleQubit) + 32 • one (.gate .cnot)
          else 2 • nativeMask m + 4 • one (.gate .singleQubit) + 6 • one (.gate .cnot)
        let q := L - 1
        if L = 0 then one (.gate .singleQubit)
        else ((q + 1) / 2) • one (.oracle .ordinary) + (q / 2) • one (.oracle .inverse) +
          q • phase + one (.oracle .controlled) +
          (if (q + 1) % 2 = 0 then one (.oracle .inverse) + 2 • one (.gate .singleQubit) else 0) +
          phase + 11 • one (.gate .singleQubit) + 6 • one (.gate .cnot)
      resident := SpacePool.ofCounts
        [(.quantumSystems 2, (if L = 0 then 1 + m else 1 + (1 + (1 + m))) + n)]
      auxiliary := SpacePool.ofCounts
        [(.quantumSystems 2, (if L = 0 then 1 + m else 1 + (1 + (1 + m))) + n)]
      codeSize := 2 + (if L = 0 then 1 else 30 * (50 + (80 * m + 80) * L)) }
  quantumTimeLimit := 15 * ((40 * m + 21) * L + 20)

private lemma layoutSpace (width : Nat) :
    SpacePool.ofQuantumLayout (UnitaryExecution.Owned.Binary.layout width) =
      SpacePool.ofCounts [(.quantumSystems 2, width)] :=
  SpacePool.spacePool_ofQuantumLayout_uniform_eq_ofCounts width 2 Fin.val Fin.val_injective

private lemma literalAncillas (m L : Nat) :
    Execution.Selected.complexAncillas m L = (if L = 0 then 1 + m else 1 + (1 + (1 + m))) := by
  cases L <;> rfl

open Gate.Toffoli in
/-- The literal budget retains every original native coordinate after Toffoli expansion. -/
private lemma literalEvents (m n : Nat) {L : Nat}
    (P : Polynomial ℂ) (degree : P.natDegree ≤ L)
    (bounded : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Complex.normSq (P.eval (x : ℂ)) ≤ 1) :
    (problem m n P degree bounded).resources.events = Execution.complexBudget m n L := by
  classical
  cases L with
  | zero => rfl
  | succ l =>
      cases n <;> cases m <;>
        simp only [problem, Execution.complexBudget, Nat.succ_ne_zero, Nat.succ_sub_one,
          ↓reduceIte, KnownZero.Total.Four.complexBudget,
          KnownZero.Total.Four.unmatchedBudget, KnownZero.Total.Four.budget,
          KnownZero.Total.Four.eventPool, KnownZero.Total.Four.phaseBudget,
          KnownZero.Total.Four.nativePhaseBudget,
          map_add, map_nsmul, expandedBudget_singleton, replaceEvent,
          expandedMaskBudget_eq, maskNativeLiterals, maskToffolis] <;>
        split_ifs <;> simp only [map_zero, map_add, map_nsmul, expandedBudget_singleton,
          replaceEvent]

private lemma word_solves (m n : Nat) {L : Nat}
    (P : Polynomial ℂ) (degree : P.natDegree ≤ L)
    (bounded : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Complex.normSq (P.eval (x : ℂ)) ≤ 1)
    (word : UnitaryCircuit AlgorithmGate.model (UnitarySource.model (m + n) true true false)
      (UnitaryExecution.Owned.Binary.layout (Execution.Selected.complexAncillas m L + n)))
    (matrix : ∀ (U : UnitaryOperator (Qubits (m + n))),
      word.binaryMatrix (UnitarySource.interpretation U true true false) =
        Execution.Selected.complexTarget U P degree bounded)
    (cost : word.eventCost = Execution.complexBudget m n L)
    (depth : word.evaluatedEventDepth (fun _ => 1) ≤ 15 * ((40 * m + 21) * L + 20))
    (staticSize : word.size ≤ (if L = 0 then 1 else 30 * (50 + (80 * m + 80) * L))) :
    Algorithm.Solves (UnitaryExecution.Owned.Binary.algorithm word) (problem m n P degree bounded)
      := by
  have actual := UnitaryExecution.Owned.Binary.main (fun environment
    => word.binaryMatrix environment)
    (Execution.complexBudget m n L) (15 * ((40 * m + 21) * L + 20))
    (2 + (if L = 0 then 1 else 30 * (50 + (80 * m + 80) * L))) word
    (fun _ => rfl) (le_of_eq cost) depth (by omega)
  constructor
  · intro environment witness Reference input _valid _initialized
    exact actual.success environment () Reference input trivial trivial
  · intro environment witness Reference input valid _initialized requirement present
    apply actual.states environment () Reference input trivial trivial requirement
    change requirement ∈ [StateRequirement.unitary (UnitaryExecution.Owned.target
      (UnitaryExecution.Owned.Binary.physicalTarget (word.binaryMatrix environment.quantum)))]
    change environment.quantum = UnitarySource.interpretation witness.1 true true false ∧
      ExactBlockEncoding m n witness.1 witness.2 ∧ witness.2.IsHermitian at valid
    rw [valid.1, matrix witness.1]
    exact present
  · intro environment witness Reference input _valid _initialized
    exact actual.borrowed environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    rw [literalEvents]
    exact actual.events environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    simpa only [problem, UnitaryExecution.Owned.Binary.problem,
      UnitaryExecution.Owned.problem, UnitaryExecution.problem, layoutSpace, literalAncillas] using
      actual.resident environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    simpa only [problem, UnitaryExecution.Owned.Binary.problem,
      UnitaryExecution.Owned.problem, UnitaryExecution.problem, layoutSpace, literalAncillas] using
      actual.auxiliary environment () Reference input trivial trivial
  · intro environment witness Reference input _valid _initialized
    exact actual.time environment () Reference input trivial trivial
  · exact actual.codeSize

/-- Public polynomial data fixes one exact execution for every admitted source interpretation. -/
@[entrypoint family:=[P]]
public theorem main (m n : Nat) {L : Nat}
    (P : Polynomial ℂ) (degree : P.natDegree ≤ L)
    (bounded : ∀ x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 → Complex.normSq (P.eval (x : ℂ)) ≤ 1) :
    ∃ candidate : Algorithm _ _ _ .unit, candidate.Solves (problem m n P degree bounded) := by
  obtain ⟨word, semantic, cost, depth, _, _, staticSize⟩ :=
    Execution.Selected.exists_complex_target_execution_with_size m n P degree bounded
  refine ⟨UnitaryExecution.Owned.Binary.algorithm word, ?_⟩
  exact word_solves m n P degree bounded word semantic cost depth staticSize

end
end QuantumAlg.QSP.MultiQubit.QSVT.Witness.HermitianComplex
