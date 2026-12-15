/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Supported.Pool
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Uniform.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Scalar.Spec
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.ClassicalCounts
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Scalar
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Coordinates

/-! # Original supported classical and unit-depth bounds, with a common syntax allowance -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityMachine
open ResourcePool (weightedCount)
open Resource.Event (classicalOperationWeight)

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma evenAttempt_unit (width : Nat) :
    weightedCount (fun _ => 1) (evenAttemptBudget width) = 4 * width + 15 :=
  evenAttempt_weighted width (fun _ => 1) fun _ => rfl

private lemma even_boundaries (width count : Nat) :
    let ledger := initialBudget width + (ResourcePool.scale count (evenAttemptBudget width) +
      CapacityLoop.terminalBudget width)
    weightedCount classicalOperationWeight ledger = count * (4 * width + 15) + 2 ∧
      weightedCount (fun _ => 1) ledger = 3 * width + count * (4 * width + 15) + 2 := by
  simp [initialBudget, CapacityLoop.terminalBudget, ResourcePool.scale, evenAttempt_count,
    evenAttempt_unit, Resource.Event.classicalOperationWeight]
  omega

private lemma scalar_native_round_counts (N : Nat) :
    Scalar.roundCnot N = 4 * (modulusBits N) ^ 2 + modulusBits N ∧
      Scalar.roundSingleQubit N = 6 * (modulusBits N) ^ 2 + 4 * modulusBits N :=
  native_gate_polynomials (modulusBits N)

private lemma native_quantum_round (N : Nat) :
    Scalar.roundSingleQubit N + Scalar.roundCnot N + 1 =
      10 * (modulusBits N) ^ 2 + 5 * modulusBits N + 1 := by
  obtain ⟨cnot, single⟩ := scalar_native_round_counts N
  rw [single, cnot]
  omega

/-- The common bound holds for every stored path and includes both possible attempt kinds. -/
lemma runAtCount_unitDepth_common_le (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (width : Nat) (positive : 0 < width)
    (legal : 2 ≤ width) (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.depth (fun _ => 1) path ≤
      3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 := by
  let run := runAtCount base noQuantum width positive modulus count
  have upper := Circuit.depth_le_weightedCount_of_pool_le run.code (fun _ => 1)
    (eventBudget width count) path (Rational.runAtCount_pool_le base noQuantum width positive
      modulus count path)
  rw [unit_weight_split, quantum_time_ledger, remaining_ledger] at upper
  refine upper.trans ((Nat.add_le_add_right
    (Nat.add_le_add_right (eventBudget_classical width count legal) _) _).trans ?_)
  exact le_of_eq (by ring)

private lemma even_depth_comparison {N : Nat} (above : 2 < N) (even : Even N) (count : Nat) :
    3 * modulusBits N + count * (4 * modulusBits N + 15) + 2 ≤
      Scalar.wholeRunDepth N count := by
  let width := modulusBits N
  let other := Scalar.roundSingleQubit N + Scalar.roundCnot N + 1 + Scalar.roundMeasurements N
  have classicalFormula : Scalar.roundClassicalOperations N = 46 * width + 172 := by
    rw [Scalar.roundClassicalOperations_polynomial, ite_eq_left ⟨above, even⟩]
  have simpleClass : 4 * width + 15 ≤ 46 * width + 172 := by omega
  have wider : 46 * width + 172 ≤ other + (46 * width + 172) := Nat.le_add_left _ _
  have depthFormula : Scalar.wholeRunDepth N count =
      3 * width + count * (other + (46 * width + 172)) + 2 := by
    simp only [Scalar.wholeRunDepth, Scalar.roundEvents, Scalar.qubits, classicalFormula, other]
    rfl
  rw [depthFormula]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left count (simpleClass.trans wider)) _) _

private lemma odd_depth_comparison {N : Nat} (odd : ¬ Even N) (count : Nat) :
    3 * modulusBits N + count * (66 * (modulusBits N) ^ 2 + 232 * modulusBits N + 317) + 2 =
      Scalar.wholeRunDepth N count := by
  let width := modulusBits N
  have classicalFormula : Scalar.roundClassicalOperations N =
      56 * width ^ 2 + 222 * width + 316 := by
    rw [Scalar.roundClassicalOperations_polynomial, ite_eq_right (fun h => odd h.2)]
  have measurements : Scalar.roundMeasurements N = 5 * width := by
    change 2 * width + 3 * width = 5 * width
    omega
  rw [Scalar.wholeRunDepth, Scalar.roundEvents, native_quantum_round, measurements,
    classicalFormula]
  change 3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 =
    3 * width + count * (10 * width ^ 2 + 5 * width + 1 + 5 * width +
      (56 * width ^ 2 + 222 * width + 316)) + 2
  ring

private lemma common_units (width count : Nat) (wide : 2 ≤ width) :
    weightedCount (fun _ => 1) (eventBudget width count) ≤
      3 * width + count * (66 * width ^ 2 + 232 * width + 317) + 2 := by
  rw [unit_weight_split, quantum_time_ledger, remaining_ledger]
  exact (Nat.add_le_add_right
    (Nat.add_le_add_right (eventBudget_classical width count wide) _) _).trans
      (le_of_eq (by ring))

private lemma even_scalar {N : Nat} (above : 2 < N) (even : Even N) (count : Nat) :
    let width := modulusBits N
    let ledger := initialBudget width + (ResourcePool.scale count (evenAttemptBudget width) +
      CapacityLoop.terminalBudget width)
    weightedCount classicalOperationWeight ledger ≤ Scalar.classicalOperations N count ∧
      weightedCount (fun _ => 1) ledger ≤ Scalar.wholeRunDepth N count := by
  let width := modulusBits N
  have classicalFormula : Scalar.roundClassicalOperations N = 46 * width + 172 := by
    rw [Scalar.roundClassicalOperations_polynomial, ite_eq_left ⟨above, even⟩]
  have simpleClass : 4 * width + 15 ≤ 46 * width + 172 := by omega
  obtain ⟨classical, units⟩ := even_boundaries width count
  dsimp only
  constructor
  · rw [classical, Scalar.classicalOperations, classicalFormula]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left count simpleClass) 2
  · exact units.le.trans (even_depth_comparison above even count)

private lemma odd_scalar {N : Nat} (odd : ¬ Even N) (wide : 2 ≤ modulusBits N) (count : Nat) :
    weightedCount classicalOperationWeight (eventBudget (modulusBits N) count) ≤
        Scalar.classicalOperations N count ∧
      weightedCount (fun _ => 1) (eventBudget (modulusBits N) count) ≤
        Scalar.wholeRunDepth N count := by
  let width := modulusBits N
  have classicalFormula : Scalar.roundClassicalOperations N =
      56 * width ^ 2 + 222 * width + 316 := by
    rw [Scalar.roundClassicalOperations_polynomial, ite_eq_right (fun h => odd h.2)]
  constructor
  · rw [Scalar.classicalOperations, classicalFormula]
    exact eventBudget_classical width count wide
  · exact (common_units width count wide).trans_eq (odd_depth_comparison odd count)

private lemma supportedPool_scalar {N : Nat} (above : 2 < N) (wide : 2 ≤ modulusBits N)
    (count : Nat) :
    let width := modulusBits N
    let ledger := initialBudget width + (ResourcePool.scale count (supportedAttemptBudget N width) +
      CapacityLoop.terminalBudget width)
    weightedCount classicalOperationWeight ledger ≤ Scalar.classicalOperations N count ∧
      weightedCount (fun _ => 1) ledger ≤ Scalar.wholeRunDepth N count := by
  by_cases even : Even N
  · simpa only [supportedAttemptBudget, ite_eq_left even] using even_scalar above even count
  · simpa only [supportedAttemptBudget, ite_eq_right even, eventBudget,
      CapacityLoop.eventBudget] using odd_scalar even wide count

/-- Both original scalar counts apply on the positive-probability paths of the same native run. -/
lemma supported_classical_and_depth (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N (modulusBits N))
    (wide : 2 ≤ modulusBits N) (positive : 0 < modulusBits N)
    (modulus : CInputRef base (.unsignedWord (modulusBits N + 1))) (count : Nat)
    {Reference : Register}
    (original : OracleInput (CapacityQuery.model (modulusBits N)).classicalOracles base Reference)
    (legal : ∀ entry, 0 < (original.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let run := runAtCount base noQuantum (modulusBits N) positive modulus (count + 1)
    ∀ path, run.Supports (CapacityQuery.environment bounds) Reference original.state path →
      weightedCount classicalOperationWeight (run.code.resourcePool path) ≤
        Scalar.classicalOperations N (count + 1) ∧
        run.code.depth (fun _ => 1) path ≤ Scalar.wholeRunDepth N (count + 1) := by
  let run := runAtCount base noQuantum (modulusBits N) positive modulus (count + 1)
  let environment := CapacityQuery.environment bounds
  let output := run.execute environment Reference original.state
  dsimp only
  intro path support
  change 0 < ((output.mapClassical (fun record => record.2.2.2)).block path).mass at support
  obtain ⟨record, same, present⟩ := (ExecutionState.mapClassical_block_mass_pos_iff
    output (fun entry => entry.2.2.2) path).mp support
  have ledger := runAtCount_supported_pool base noQuantum declared bounds positive modulus
    count original legal record present
  have old := supportedPool_scalar declared.modulus_gt_two wide (count + 1)
  rw [← same]
  exact ⟨(ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight ledger).trans
    old.1, (Circuit.depth_le_weightedCount_of_pool_le run.code (fun _ => 1) _
      record.2.2.2 ledger).trans old.2⟩

end

end QuantumAlg.Factoring.ShorStyle.Rational
