/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.GuardPaths
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.NativePaths.Prefix
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Success.Canonical

/-! # The same returned run path satisfies the original quantum and group bounds -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource RetryController
open Geometry (ofProblem)

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

private lemma native_paths_after_prefix {pre mid post : RuntimeCtx .quantum}
    (first : Circuit ((ofProblem source).model G) pre mid)
    (second : Circuit ((ofProblem source).model G) mid post)
    (environment : ((ofProblem source).model G).Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State pre Reference
      (((ofProblem source).model G).HiddenState × H))
    {loops attempts time : Nat}
    (quiet : ∀ path, NativePathEnvelope source first path 0 0 0)
    (next : PositivePath second environment (first.execute environment Reference state)
      (fun path => NativePathEnvelope source second path loops attempts time)) :
    PositivePath (first.seq second) environment state
      (fun path => NativePathEnvelope source (first.seq second) path loops attempts time) := by
  intro row live
  obtain ⟨left, right⟩ := positivePath_sequence first second environment Reference state
    (fun path => NativePathEnvelope source first path 0 0 0)
    (fun path => NativePathEnvelope source second path loops attempts time)
    (fun record _ => quiet record.2.2.2) next row live
  simpa only [Nat.zero_add] using NativePathEnvelope.seq source left right

private abbrev usedEnvelope {pre post : RuntimeCtx .quantum}
    (code : Circuit ((ofProblem source).model G) pre post) (path : code.Path) : Prop :=
  let used := executedCount source
  NativePathEnvelope source code path used used (used * originalTimeRound source)

private lemma scope_paths_from_terminal {ctx : RuntimeCtx .quantum}
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (move : Transport ctx inner) → cells.TransportSeparated move →
      ctx.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
        Circuit ((ofProblem source).model G) inner inner)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference
      (((ofProblem source).model G).HiddenState × H))
    (code : Circuit ((ofProblem source).model G) (terminalFrameFrom (Transport.id ctx) rfl shapes).1
      (terminalFrameFrom (Transport.id ctx) rfl shapes).1)
    (same : terminalCircuit (model := (ofProblem source).model G) (Transport.id ctx) rfl
      shapes body = code)
    (bound : PositivePath code (proofEnvironment source)
      (terminalStateFrom (Transport.id ctx) rfl Reference shapes state)
      (usedEnvelope source code)) :
    let scope := withCellsWithQuantumWiresFrom (model := (ofProblem source).model G)
      (Transport.id ctx) rfl shapes body
    PositivePath scope (proofEnvironment source) state (usedEnvelope source scope) := by
  let rule : ScopedPathPredicate ((ofProblem source).model G) := fun {_} code path =>
    usedEnvelope source code path
  refine withCells_positive_terminal (model := (ofProblem source).model G) (Transport.id ctx) rfl
    shapes body (proofEnvironment source) Reference state rule ?_ ?_
  · intro inner key shape fresh child path available
    exact ⟨available.query, available.cnot, available.single, available.group, available.time⟩
  · rw [same]
    exact bound

private lemma scoped_body_native_paths
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (input : State (inputContext (ofProblem source) G) Reference
      (((ofProblem source).model G).HiddenState × H))
    (normal : input.IsNormalized)
    (matched : PositiveStores input
      (fun store => (inputRefs (ofProblem source) G).Matches store source)) :
    let body := scopedBody (ofProblem source) G fits
    PositivePath body (proofEnvironment source)
      (actualBeforeScope (ofProblem source) G (proofEnvironment source) Reference input)
      (usedEnvelope source body) := by
  let geom := ofProblem source
  let finish := actualBeforeScope geom G (proofEnvironment source) Reference input
  let terminal := ScopedRounds.program geom G (actualScope geom G fits)
  let entered := actualScopeInput geom G (proofEnvironment source) Reference input
  have seeded := canonicalScope_input_seeded source input normal
  have admitted := canonicalScope_input_matches source fits input matched
  have correct : PositivePath terminal (proofEnvironment source) entered
      (usedEnvelope source terminal) :=
    canonicalScope_native_paths source fits (Geometry.ofProblem_order_fits source) entered
      seeded.1 admitted seeded.2
  exact scope_paths_from_terminal source (controlShapes geom ++ retryShapes geom)
    (canonicalBody geom G fits) finish terminal (actual_terminal_code geom G fits) correct

private lemma canonical_code_paths
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register} {H : Type} [Fintype H]
    (input : State (inputContext (ofProblem source) G) Reference
      (((ofProblem source).model G).HiddenState × H))
    (normal : input.IsNormalized)
    (matched : PositiveStores input
      (fun store => (inputRefs (ofProblem source) G).Matches store source)) :
    let code := canonicalCircuit (ofProblem source) G fits
    PositivePath code (proofEnvironment source) input (usedEnvelope source code) := by
  let geom := ofProblem source
  let used := executedCount source
  let bank := prepareBank geom G
  let samples := allocateReadouts geom G (capacity geom)
  let output := allocateResult geom G
  let work := scopedBody geom G fits
  let awaitSamples := bank.execute (proofEnvironment source) Reference input
  let awaitOutput := samples.execute (proofEnvironment source) Reference awaitSamples
  have scopedPaths := scoped_body_native_paths source fits input normal matched
  have final := native_paths_after_prefix source output work (proofEnvironment source)
    Reference awaitOutput (loops := used) (attempts := used)
    (time := used * originalTimeRound source)
    (allocateResult_empty source) scopedPaths
  have middle := native_paths_after_prefix source samples (output.seq work)
    (proofEnvironment source) Reference awaitSamples (allocateReadouts_empty source) final
  exact native_paths_after_prefix source bank (samples.seq (output.seq work))
    (proofEnvironment source) Reference input (prepareBank_path_limits source) middle

private lemma runPaths_of_code {pre post : RuntimeCtx .quantum} {shape : CShape}
    (program : AlgorithmRun ((ofProblem source).model G) pre post shape)
    (code : Circuit ((ofProblem source).model G) pre post) (same : program.code = code)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles pre Reference)
    (paths : PositivePath code (proofEnvironment source)
      (runInputHistory (model := (ofProblem source).model G) input) (usedEnvelope source code)) :
    ∀ row, 0 < ((program.execute (proofEnvironment source) Reference input.state).block row).mass →
      usedEnvelope source program.code row.2.2.2 := by
  subst code
  exact paths

private lemma run_exactNative_paths
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    let code := (run (ofProblem source) G fits).code
    ∀ row, 0 < (((run (ofProblem source) G fits).execute (proofEnvironment source) Reference
      input.state).block row).mass →
      NativePathEnvelope source code row.2.2.2 (executedCount source) (executedCount source)
        (executedCount source * originalTimeRound source) := by
  let executable := run (ofProblem source) G fits
  let code := canonicalCircuit (ofProblem source) G fits
  let started := runInputHistory (model := (ofProblem source).model G) input
  have history := admittedRunHistory source input admitted
  have paths := canonical_code_paths source fits started history.1 history.2
  have same : executable.code = code := rfl
  exact runPaths_of_code source executable code same input paths

/-- Every positive history of the declared run meets the original published physical limits. -/
lemma run_original_native_bounds
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    let code := (run (ofProblem source) G fits).code
    let limits := BinaryEndpoint.publicCoordinates source
    ∀ row, 0 < (((run (ofProblem source) G fits).execute (proofEnvironment source) Reference
      input.state).block row).mass →
      let path := row.2.2.2
      let pool := code.resourcePool path
      ResourcePool.count (.oracle (model := (ofProblem source).model G) .ux) pool =
        executedCount source ∧
      ResourcePool.count (.oracle (model := (ofProblem source).model G) .ux) pool ≤
        limits.uxQueries ∧
      ResourcePool.count (.gate (model := (ofProblem source).model G) .cnot) pool ≤
        limits.cnotGates ∧
      ResourcePool.count (.gate (model := (ofProblem source).model G) .singleQubit) pool ≤
        limits.singleQubitGates ∧
      ResourcePool.count (.classicalQuery (model := (ofProblem source).model G)
        .groupOperation) pool ≤
        limits.groupOperations ∧
      code.quantumTime path ≤ BinaryEndpoint.quantumTimeLimit source := by
  let t := OrderPreparation.width source
  let used := executedCount source
  intro code limits row live
  have actual := run_exactNative_paths source fits input admitted row live
  have paid : used ≤ BinaryEndpoint.sampleCount source := by
    by_cases one : source.order = 1
    · simp [used, executedCount, one]
    · simpa only [used, executedCount, one, ite_false]
        using cappedRetryCount_le_sampleCount source one
  have group : used * (2 * t) ≤ limits.groupOperations := by
    by_cases one : source.order = 1
    · simp [limits, BinaryEndpoint.publicCoordinates, used, executedCount, one]
    · simpa only [limits, BinaryEndpoint.publicCoordinates, one, ite_false] using
        Nat.mul_le_mul_right (2 * t) paid
  have duration : used * originalTimeRound source ≤ BinaryEndpoint.quantumTimeLimit source := by
    by_cases one : source.order = 1
    · simp [used, executedCount, one]
    · exact (Nat.le_add_left _ _).trans
        (selected_rounds_original_time_le source one fits used paid)
  have single : used * originalSingleRound source ≤ limits.singleQubitGates := by
    simpa only [limits, BinaryEndpoint.publicCoordinates, originalSingleRound,
      Reusable.bankWidth, Reusable.sampleWidth, two_mul] using
        Nat.mul_le_mul_right (originalSingleRound source) paid
  exact ⟨actual.query, actual.query.le.trans paid,
    actual.cnot.trans (Nat.mul_le_mul_right (originalCnotRound source) paid),
    actual.single.trans single, (actual.group .groupOperation).trans group,
    actual.time.trans duration⟩

private def groupSelectionWork
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    (path : (run (ofProblem source) G fits).code.Path) : Nat :=
  ResourcePool.count (.classicalQuery (model := (ofProblem source).model G)
      .equalityTest)
    ((run (ofProblem source) G fits).code.resourcePool path) *
    groupCheckControlLimit G (OrderPreparation.width source)

/-- Each completed check reserves the full bound for its executed finite selectors. -/
lemma run_groupSelectionWork_le
    (fits : groupWidth source + 1 ≤ OrderPreparation.width source)
    {Reference : Register}
    (input : OracleInput ((ofProblem source).model G).classicalOracles
      (inputContext (ofProblem source) G) Reference)
    (admitted : InputAdmitted (ofProblem source) source (proofEnvironment source)
      input.caller.localState) :
    ∀ row, 0 < (((run (ofProblem source) G fits).execute (proofEnvironment source) Reference
      input.state).block row).mass →
      groupSelectionWork source fits row.2.2.2 ≤
        capacity (ofProblem source) * groupCheckControlLimit G (OrderPreparation.width source) := by
  let geom := ofProblem source
  let used := executedCount source
  intro row live
  have actual := run_exactNative_paths source fits input admitted row live
  have checks : ResourcePool.count (.classicalQuery (model := (ofProblem source).model G)
      .equalityTest)
      ((run geom G fits).code.resourcePool row.2.2.2) ≤ used := by
    simpa only [groupServiceCallsPerAttempt, Nat.mul_one] using actual.group .equalityTest
  have reserved : used ≤ capacity geom := by
    by_cases one : source.order = 1
    · simp [used, executedCount, one]
    · simpa only [geom, used, executedCount, one, ite_false, calibratedCount, capacity,
        Geometry.ofProblem]
        using cappedRetryCount_le_capacity source one
  exact Nat.mul_le_mul_right _ (checks.trans reserved)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
