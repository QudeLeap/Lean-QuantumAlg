/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Resources

/-! # Literal event allowance for reading and loading the measured source bank -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation

open Execution ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured

noncomputable section

private abbrev Model := ShortDLP.CompiledMAU.Recycling.model

/-- Both actual native instructions are executed before the fixed source flip. -/
def seedClassicalTrace (width : Nat) : List (Resource.Event Model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.wordUnary .increment (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := Model)
      (.wordBinary .equal (width + 1)))]

private lemma seedClassical_trace {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedClassical width modulus).Path) :
    (seedClassical width modulus).eventTrace path = seedClassicalTrace width := by
  change ((BitWord.instruction (execution := Model) (seedIncrement ctx width)).eventTrace path.1 ++
    (BitWord.instruction (execution := Model) (seedEqual width modulus)).eventTrace path.2) = _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma seedSelect_pool {ctx : RuntimeCtx .quantum} (width : Nat)
    (wires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (path : (seedSelect (width + 1) wires).Path) :
    (seedSelect (width + 1) wires).resourcePool path ≤
      ResourcePool.singleton (model := Model) (.gate .singleQubit) := by
  change Sum Unit Unit at path
  cases path with
  | inl path =>
      change ResourcePool.ofList ([] : List (Resource.Event Model)) ≤ _
      rw [ResourcePool.ofList_nil]
      exact zero_le
  | inr path =>
      change ResourcePool.ofList ([.gate AlgorithmGate.Coordinate.singleQubit] :
          List (Resource.Event Model)) ≤ _
      simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero, le_refl]

/-- Both paid word instructions and at most one selected X are charged for a source load. -/
def seedEventBudget (width : Nat) : ResourcePool Model :=
  ResourcePool.ofList (seedClassicalTrace width) +
    ResourcePool.singleton (model := Model) (.gate .singleQubit)

/-- The actual initial or repeated source reload respects the same independent event allowance. -/
lemma seedProgram_pool_le {ctx : RuntimeCtx .quantum} (width : Nat)
    (wires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (path : (seedProgram width wires modulus).Path) :
    (seedProgram width wires modulus).resourcePool path ≤ seedEventBudget width := by
  cases width with
  | zero =>
      change ResourcePool.ofList ([] : List (Resource.Event Model)) ≤ _
      rw [ResourcePool.ofList_nil]
      exact zero_le
  | succ width =>
      let body := seedBody (width + 1) wires modulus
      let innerPath : body.Path := path
      change ResourcePool.ofList ((seedClassical (width + 1) modulus).eventTrace innerPath.1 ++
        (seedSelect (width + 1) wires).eventTrace innerPath.2) ≤ _
      rw [ResourcePool.ofList_append, seedClassical_trace]
      exact add_le_add le_rfl (seedSelect_pool width wires innerPath.2)

/-- The actual preparation charge sums all created qubits and the source loader. -/
def runtimePrepareEventBudget (width : Nat) : ResourcePool Model :=
  ResourcePool.scale (2 * width + 4)
    (ResourcePool.singleton (model := Model) (.preparation (2 : ℕ+))) + seedEventBudget width

/-- The paid loader contributes two classical instructions and no other classical charge. -/
lemma seedEventBudget_classicalOperations (width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (seedEventBudget width) = 2 := by
  simp only [seedEventBudget, seedClassicalTrace, ResourcePool.ofList_cons,
    ResourcePool.ofList_nil, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, ResourcePool.weightedCount_zero,
    Resource.Event.classicalOperationWeight]

/-- Creating the bank adds no classical operation beyond the actual two-instruction loader. -/
lemma runtimePrepareEventBudget_classicalOperations (width : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (runtimePrepareEventBudget width) = 2 := by
  rw [runtimePrepareEventBudget, ResourcePool.weightedCount_add,
    seedEventBudget_classicalOperations]
  simp only [ResourcePool.scale, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
    Nat.mul_zero, Nat.zero_add]

/-- The actual paid preparation fits this independent allowance on all syntactic paths. -/
lemma runtimePrepare_pool_le (caller : RuntimeCtx .quantum)
    (noQuantum : caller.quantumWires = []) (m ell width : Nat)
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (path : (runtimePrepare caller noQuantum m ell width modulus).Path) :
    (runtimePrepare caller noQuantum m ell width modulus).resourcePool path ≤
      runtimePrepareEventBudget width := by
  rw [Circuit.resourcePool, runtimePrepare_trace, ResourcePool.ofList_append,
    ResourcePool.ofList_replicate, runtimePrepareEventBudget]
  exact add_le_add le_rfl (seedProgram_pool_le width (context_wires caller noQuantum m ell width)
    (PreparationObservation.preparedInput caller noQuantum m ell width modulus) path.2)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
