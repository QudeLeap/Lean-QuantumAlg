/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.NumberTheory.GCD.Program
import all QuantumAlg.Algorithms.Classical.NumberTheory.GCD.Program
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Components.Classical.Word
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Preservation
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Space
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Step
import all QuantumAlg.Components.Classical.Model.BitWord.Selection
import all QuantumAlg.Util.Classical.NumberTheory.Euclidean

/-!
# Total native fixed-width GCD endpoint

The actual circuit allocates its result, executes the expanded Euclidean
schedule, releases each lexical cell and retains a complete output manifest.
The classical GCD used in factoring is described in [Sho95, source.tex:1132-1140].
The concrete native event and storage allowances below are proved from this
expanded implementation, rather than attributed to the paper.
-/

namespace QuantumAlg.ClassicalEndpoints.NumberTheory.GCD

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open ClassicalRoutines.NumberTheory.GCD

/-- Independent total fixed-width GCD specification.

**Input.**
- Two unsigned `width`-bit integers; all intrinsic values, zero operands and
  width zero are admitted, with arbitrary classical-reference correlations.
**Output.**
- Their exact greatest common divisor as a `width`-bit word. The complete
  manifest retains both the borrowed input pair and the actual result.
**Resource budget.**
- Four initialization events, at most `2 * width + 1` five-event Euclidean
  iterations, and one final copy, with every native operation coordinate kept.
- At most `7 * width + 1` resident and `5 * width + 1` auxiliary classical
  bits, including the retained result and the temporary division pair.
- The circuit stores 28 nodes. It uses no quantum systems or quantum time.
**Success.**
- The exact relation holds with probability one. The borrowed pair retains
  its complete joint correlations with every external reference.
**Source.**
- [Sho95, source.tex:1132-1140] uses classical Euclidean GCD in factoring.
  The concrete native allowances are derived from this expanded circuit.
-/
@[expose] public def problem (width : Nat) :
    Problem (.classical BitWord.model .empty) (inputContext width) (outputContext width)
      (outputShape width) where
  Witness := Unit
  valid := fun _ _ _ => True
  initialization := fun _ _ _ => True
  accepts := fun _ _ => accepts width
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := ResourcePool.ofList (model := .classical BitWord.model .empty)
        [.classicalOperation (.wordUnary .copy width), .classicalOperation (.wordUnary .copy width),
          .classicalOperation (.wordBinary .equal width), .classicalOperation (.bit .not)] +
        (ResourcePool.scale (2 * width + 1)
          (ResourcePool.ofList (model := .classical BitWord.model .empty)
            [.classicalOperation (.divRem width width),
              .classicalOperation (.wordUnary .copy width),
              .classicalOperation (.wordUnary .copy width),
              .classicalOperation (.wordBinary .equal width), .classicalOperation (.bit .not)]) +
          ResourcePool.singleton (model := .classical BitWord.model .empty)
            (.classicalOperation (.wordUnary .copy width)))
      resident := SpacePool.ofCounts [(.classicalBits, 7 * width + 1)]
      auxiliary := SpacePool.ofCounts [(.classicalBits, 5 * width + 1)]
      codeSize := 28 }
  quantumTimeLimit := 0

private lemma literal_events (width : Nat) :
    (problem width).resources.events = nativeEnvelope (.classical BitWord.model .empty) width := by
  unfold problem nativeEnvelope initializationEvents remainderEvents
  unfold ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel BitWord.selectedCoordinate
  rfl

private noncomputable def finalStore (width : Nat) (store : Execution.Store (inputContext width)) :
    Execution.Store (outputContext width) :=
  (retainedStep (model := .classical BitWord.model .empty) (inputRef width) ⟨1⟩ (resultFresh
    width) store).1

private lemma finalStore_accepts (width : Nat) (store : Execution.Store (inputContext width)) :
    accepts width store ((finalStore width store).read (resultRead width)) := by
  unfold accepts
  have actual := congrArg CShape.Value.toNat
    (gcdRetained_read_result (model := .classical BitWord.model .empty) (inputRef width) ⟨1⟩
      (resultFresh width) store)
  refine actual.trans ?_
  cases value : store.read (inputRef width) with
  | product left right =>
      cases left
      cases right
      rfl

private lemma actual_resident (width : Nat) (path : (code width).Path) :
    (code width).peakResidentSpace path ≤
      (SpacePool.ofCounts [(.classicalBits, 7 * width + 1)] : SpacePool .classical) := by
  refine (gcdRetained_resident_le (model := .classical BitWord.model .empty)
    (inputRef width) ⟨1⟩ (resultFresh width) path).trans ?_
  intro axis
  cases axis
  change (width + width) + (5 * width + 1) ≤ 7 * width + 1
  omega

private lemma actual_auxiliary (width : Nat) (path : (code width).Path) :
    (code width).peakAuxiliarySpace path ≤
      (SpacePool.ofCounts [(.classicalBits, 5 * width + 1)] : SpacePool .classical) := by
  refine (gcdRetained_auxiliary_le (model := .classical BitWord.model .empty)
    (inputRef width) ⟨1⟩ (resultFresh width) path).trans ?_
  intro axis
  cases axis
  change 0 + (5 * width + 1) ≤ 5 * width + 1
  omega

private def finalRecord (width : Nat)
    (entry : Execution.Store (inputContext width) × ClassicalOracleModel.empty.HiddenState) :
    (algorithm width).run.Record :=
  let result := retainedStep (model := .classical BitWord.model .empty)
    (inputRef width) ⟨1⟩ (resultFresh width) entry.1
  (result.1, (entry.2, (entry.1, result.2)))

private lemma execution_eq_map (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    (Reference : Register)
    (state : ExecutionState
      (Execution.Store (inputContext width) × ClassicalOracleModel.empty.HiddenState)
      (Register.prod (inputContext width).register Reference)) :
    (algorithm width).run.execute environment Reference state =
      state.mapClassical (finalRecord width) := by
  change (retainedCircuit (model := .classical BitWord.model .empty)
    (inputRef width) ⟨1⟩ (resultFresh width)).execute environment Reference
      (state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))) = _
  rw [gcdRetained_execute]
  simp only [ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma relational_distribution (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext width) Reference) :
    (algorithm width).relationalDistribution environment input =
      (input.state.toPMF input.normalized).map
        (fun store => (store.1, (finalStore width store.1).read (resultRead width))) := by
  apply AlgorithmRun.relationalDistribution_eq_map_of_block_mass
    (algorithm width).run environment input (finalRecord width)
  intro record
  rw [execution_eq_map]

private lemma success_probability (width : Nat)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (inputContext width) Reference) :
    (1 : ENNReal) ≤ ((algorithm width).relationalDistribution environment input).toOuterMeasure
      {pair | accepts width pair.1 pair.2} := by
  rw [relational_distribution]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro pair supported
  obtain ⟨store, _inputSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact finalStore_accepts width store.1

/-- The complete expanded native GCD algorithm meets its independent total contract. -/
@[entrypoint] public theorem main (width : Nat) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem width) := by
  refine ⟨algorithm width, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initialization
    exact success_probability width environment input
  · intro _environment _witness _Reference _input _valid _initialization _requirement impossible
    cases impossible
  · intro environment _witness Reference input _valid _initialization
    apply AlgorithmRun.restoresBorrowed_of_circuit
    intro reference history _ state
    exact Circuit.borrowedRestored_of_noBorrowedQuantum
      (code width) environment (by rfl) reference state
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    change (code width).resourcePool path ≤ (problem width).resources.events
    rw [literal_events]
    exact gcdRetained_pool_le (model := .classical BitWord.model .empty) (inputRef width) ⟨1⟩
      (resultFresh width) path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_resident width path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact actual_auxiliary width path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    exact le_of_eq (Circuit.quantumTime_classicalModel _ _)
  · change (code width).size ≤ 28
    unfold code
    exact le_of_eq (retainedCircuit_size (model := .classical BitWord.model .empty)
      (inputRef width) ⟨1⟩ (resultFresh width))

end

end QuantumAlg.ClassicalEndpoints.NumberTheory.GCD
