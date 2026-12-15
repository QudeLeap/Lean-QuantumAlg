/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
public import QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum
import all QuantumAlg.Core.Execution.Borrowed.Support

/-! # A single native endpoint for the advertised public geometry -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

omit [Fintype G] in
/-- Every positive source order has room for its actual order word in the phase register. -/
public lemma Geometry.ofProblem_fits (source : KnownOrderProblem G) :
    (Geometry.ofProblem source).orderWidth + 1 ≤ (Geometry.ofProblem source).phaseWidth := by
  change Nat.clog 2 source.order < Nat.clog 2 (12 * source.order)
  apply (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
  by_cases unit : source.order = 1
  · rw [unit, Nat.clog_one_right, Nat.pow_zero]
    decide
  · have nontrivial : 1 < source.order := by have := source.order_pos; omega
    have prior : 2 ^ (Nat.clog 2 source.order - 1) < source.order :=
      Nat.pow_pred_clog_lt_self Nat.one_lt_two nontrivial
    have positive := Nat.clog_pos Nat.one_lt_two nontrivial
    calc
      2 ^ Nat.clog 2 source.order = 2 ^ (Nat.clog 2 source.order - 1 + 1) := by
        congr 1
        omega
      _ = 2 ^ (Nat.clog 2 source.order - 1) * 2 := by rw [pow_succ]
      _ < 12 * source.order := by omega

omit [Fintype G] in
/-- The runtime word has one more digit than the original order logarithm. -/
lemma Geometry.ofProblem_order_fits (source : KnownOrderProblem G) :
    source.order < 2 ^ ((Geometry.ofProblem source).orderWidth + 1) := by
  have smaller : source.order ≤ 2 ^ (Geometry.ofProblem source).orderWidth :=
    Nat.le_pow_clog Nat.one_lt_two _
  have positive := Nat.two_pow_pos (Geometry.ofProblem source).orderWidth
  rw [pow_succ]
  omega

/-- Neither a source problem nor its secret is an executable argument. -/
public def run (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    AlgorithmRun (geometry.model G) (inputContext geometry G) (resultContext geometry G)
      (.option (.unsignedWord geometry.phaseWidth)) where
  code := canonicalCircuit geometry G fits
  output := Output.all (resultContext geometry G)
    (.read (.storage (resultRef geometry G).toCStorageRef))

/-- The contract and caller share the same original group and Fourier geometry. -/
@[expose] public def algorithm (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    Algorithm (geometry.model G) (inputContext geometry G) (resultContext geometry G)
      (.option (.unsignedWord geometry.phaseWidth)) where
  run := run geometry G fits

/-- Admissibility fixes each borrowed field in the supported caller stores. -/
public def InputAdmitted (geometry : Geometry) (source : KnownOrderProblem G)
    (environment : (geometry.model G).Environment)
    (localState : ExecutionState (Store (inputContext geometry G))
      (inputContext geometry G).register) : Prop :=
  ∃ same : Geometry.ofProblem source = geometry,
    environment = sourceEnvironment geometry source same ∧
      ∀ store, 0 < (localState.block store).mass → (inputRefs geometry G).Matches store source

/-- Each positive input record in the full execution has its admitted borrowed readings. -/
lemma inputAdmitted_supported {geometry : Geometry} (source : KnownOrderProblem G)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference)
    (admitted : InputAdmitted geometry source environment input.caller.localState)
    (entry : Store (inputContext geometry G) × (geometry.model G).HiddenState)
    (positive : 0 < (input.state.block entry).mass) :
    (inputRefs geometry G).Matches entry.1 source := by
  obtain ⟨_, _, valid⟩ := admitted
  exact valid entry.1 (input.caller_local_mass_pos_of_joint entry positive)

/-- The same complete run restores the original borrowed inputs jointly with the reference. -/
lemma run_restoresBorrowed {geometry : Geometry}
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : (geometry.model G).Environment) {Reference : Register}
    (input : OracleInput (geometry.model G).classicalOracles (inputContext geometry G) Reference) :
    (run geometry G fits).RestoresBorrowed environment input :=
  AlgorithmRun.restoresBorrowed_of_noBorrowedQuantum (run geometry G fits) rfl input

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
