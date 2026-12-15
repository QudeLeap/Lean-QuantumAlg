/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform
public import QuantumAlg.Core.Algorithm
public import QuantumAlg.Components.Classical.Model.BitWord.Selection
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
public import QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Output
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Nat.Log
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Requirement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Success
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Borrowed
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Decision.Resources
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Proposal.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Endpoint.Algorithm

/-!
# Complete native residue sampling endpoint

The actual sampler retains its finite source and complete RSA parameter,
including early-factor information. It implements the independent source
distribution with full caller/reference preservation. The native allowances
include all real allocation scopes, random sampling and expanded arithmetic.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]

private lemma literal_space (kind : ProblemKind) (width : Nat) :
    SpacePool.ofCounts (kind := kind) [(.classicalBits, 27 * width + 15)] =
      additionalSpace kind width := by
  ext axis
  cases axis <;> simp [additionalSpace, SpacePool.ofShape, SpacePool.spacePool_apply_ofCounts]

/-- Independent exact preparation by the complete finite residue sampler.

**Input.**
- A compile-time modulus `N > 1`, with any incoming caller storage and any
  quantum-reference correlations, in a model granting the built-in width-indexed
  bit/word operations. The incoming hidden service state is explicit and unrestricted.
**Output.**
- The actual `16 * clog 2 N` source bits and their complete unit/factor
  parameter, retaining every caller key and both real result cells.
- The exact output distribution is the independent uniform source mapped
  through the deterministic sixteen-proposal preparation.
**Resource budget.**
- An independent native coordinate allowance of capacity `44 * clog 2 N + 163`.
- At most `27 * clog 2 N + 15` additional live classical bits, counted in both
  resident and auxiliary budgets. Every original quantum dimension is preserved.
- Abstract unit-duration depth is at most `44 * clog 2 N + 161` in either model kind.
- The complete stored syntax has size `100 * clog 2 N + 398`, including both
  decision arms and all sixteen proposals.
**Success.**
- Exact agreement of the retained source and complete parameter has probability
  one. The full incoming quantum-reference density is promised on every system,
  and all borrowed classical-quantum-reference correlations are restored.
- This exact preparation statement does not assert probability-one factoring.
**Source.**
- [Sho95, source.tex:1132-1140] supplies the random-residue and Euclidean-GCD
  reduction. The fixed sixteen-proposal adapter and native allowances are the
  concrete finite implementation of the independently specified residue source.
-/
public def problem (ctx : RuntimeCtx model.kind) (N : Nat) (nontrivial : 1 < N) :
    Problem model ctx (context ctx N) (outputShape N) :=
  let width := Nat.clog 2 N
  let wide := width + 1
  let event : Resource.ClassicalOpLabel → Resource.Event model :=
    fun label => .classicalOperation (BitWord.selectedCoordinate (execution := model) label)
  let bits := fun w => ResourcePool.singleton (event (.wordUnary .shiftLeft w)) +
    ResourcePool.singleton (event (.wordUnary .increment w))
  let scan := (ResourcePool.scale width (bits width) + ResourcePool.ofList
      [event (.wordResize width wide), event (.wordBinary .lessThan wide),
        event (.wordBinary .lessThan wide), event (.bit .and)]) +
    (ResourcePool.ofList [event (.bit .not), event (.bit .and)] +
      ResourcePool.ofList [event (.wordUnary .copy width), event (.bit .copy)])
  let gcd := ResourcePool.ofList
      [event (.wordUnary .copy wide), event (.wordUnary .copy wide),
        event (.wordBinary .equal wide), event (.bit .not)] +
    (ResourcePool.scale (2 * wide + 1) (ResourcePool.ofList
      [event (.divRem wide wide), event (.wordUnary .copy wide), event (.wordUnary .copy wide),
        event (.wordBinary .equal wide), event (.bit .not)]) +
      ResourcePool.singleton (event (.wordUnary .copy wide)))
  let result := ResourcePool.ofList
      [event (.wordUnary .copy width), event (.wordBinary .bitXor width)] +
    ResourcePool.ofList [event (.wordResize wide width), event (.bit .not)]
  let decision := ResourcePool.ofList [event (.wordUnary .copy width),
      event (.wordBinary .bitXor width), event (.wordUnary .increment width), event (.bit .xor)] +
    ((ResourcePool.singleton (event (.wordResize width wide)) +
      (gcd + (ResourcePool.ofList [event (.wordResize width wide),
        event (.wordBinary .equal wide)] +
        result))) +
      ResourcePool.singleton (event (.nominalEncoding (.packProduct width (1 + width)))))
  let extra :=
    SpacePool.ofCounts [(.classicalBits, 27 * width + 15)]
  { Witness := Unit
    valid := fun _ _ _ => True
    initialization := fun _ _ _ => True
    accepts := fun _ _ _ result => correctOutput ⟨nontrivial⟩ result
    successLB := fun _ _ => ⟨1, le_rfl⟩
    states := fun _ _ => [requirement ctx N]
    resources :=
      { events := ResourcePool.singleton (event (.randomBits (16 * width))) +
          ((ResourcePool.scale wide (bits wide) + ResourcePool.scale 16 scan) + decision)
        resident := ctx.residentSpace + extra
        auxiliary := ctx.auxiliarySpace + extra
        codeSize := 100 * width + 398 }
    quantumTimeLimit := 44 * width + 161 }

private lemma literal_events (ctx : RuntimeCtx model.kind) (N : Nat) (nontrivial : 1 < N) :
    (problem (model := model) ctx N nontrivial).resources.events = nativeEnvelope model N := by
  simp only [nativeEnvelope, Program.nativeEnvelope, Decision.nativeEnvelope,
    Decision.acceptedEnvelope, ClassicalRoutines.NumberTheory.GCD.nativeEnvelope,
    ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]
  rfl

/-- The same native run meets exact preparation, full-state and independent resource obligations. -/
@[entrypoint] public theorem main (ctx : RuntimeCtx model.kind) (N : Nat) (nontrivial : 1 < N) :
    ∃ candidate : Algorithm model ctx (context ctx N) (outputShape N),
      candidate.Solves (problem (model := model) ctx N nontrivial) := by
  refine ⟨algorithm (model := model) ctx N, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initialization
    exact samplerRetained_success (environment := environment) ctx ⟨nontrivial⟩ input
  · intro environment _witness Reference input _valid _initialization promised present
    change promised ∈ [requirement ctx N] at present
    obtain rfl := List.mem_singleton.mp present
    exact samplerRetainedRequirement_holds (environment := environment) ctx ⟨nontrivial⟩ input
  · intro environment _witness Reference input _valid _initialization
    change Execution.observeBorrowedAfter (circuit (model := model) ctx N) Reference
      ((circuit (model := model) ctx N).execute environment Reference
        (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))) =
      Execution.observeBorrowed Reference input.state
    refine (samplerRetained_borrowedRestored ctx N Reference
      (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))).trans ?_
    refine Eq.trans ?_ (Execution.observeBorrowed_mapClassical input.state
      (fun value => (value.1, (value.2, value.1))) (fun _ => rfl))
    apply congrArg (Execution.observeBorrowed Reference)
    exact mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    rw [literal_events]
    exact samplerRetained_pool_le ctx N path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    change _ ≤ ctx.residentSpace + SpacePool.ofCounts [(.classicalBits, 27 * Nat.clog 2 N + 15)]
    rw [literal_space]
    exact samplerRetained_resident_le ctx N path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    change _ ≤ ctx.auxiliarySpace + SpacePool.ofCounts [(.classicalBits, 27 * Nat.clog 2 N + 15)]
    rw [literal_space]
    exact samplerRetained_auxiliary_le ctx N path
  · intro _environment _witness _Reference _input _valid _initialization path _supported
    apply (Circuit.quantumTime_le_unitDepth _ _).trans
    exact samplerRetained_unit_depth_le ctx N path
  · exact (run_codeSize ctx N).le

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Retained
