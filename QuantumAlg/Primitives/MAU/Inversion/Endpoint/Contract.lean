/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Inversion.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Inversion.Endpoint.Execution
import all QuantumAlg.Primitives.MAU.Inversion.Endpoint.NativeSize
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.ForwardBudgetSyntax
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.CorrectedSizeSyntax
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Input.LiteralSeed
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Input.Preparation
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Native.Budget
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Accumulate.Gidney.NativeResources
import all QuantumAlg.Core.Execution.Preparation.Resources
import all QuantumAlg.Core.Base.Accounting.ResourcePool
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Util.Entrypoint.Literal.Nat
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Execution.Output
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Primitives.MAU.Inversion.Basic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Agreement
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Specification
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Target
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.State
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Accumulate.Runtime.Resources

/-!
# Complete native modular-add inversion on the original unit domain

The actual fixed preparation and shared-EEA compute, modular accumulation,
and complete inverse realize the original arbitrary-target data action.
The supplied flag and every auxiliary remain physically live and counted.
Complete supported mixed states and arbitrary external references are
covered, including the modulus-one branch after actual preparation.
-/

namespace QuantumAlg.MAU.Inversion

noncomputable section

open SharedEEA

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Independent complete modular-add inversion.

**Input.** A positive modulus N is fixed and n=size(N). The supplied
owned quantum data consists of an n-bit unit residue x, an arbitrary
canonical n-bit target t, and one flag qubit. The local density support
requires x<N, gcd(x,N)=1 and t<N. All normalized coherent or mixed states
on that support and all external-reference extensions are admitted.
Even and composite moduli and N=1 are included. Fixed auxiliary values
are produced by actual preparation, without a caller clean-work premise.

**Output.** The complete joint arithmetic action is
(x,t,flag) -> (x,t+x^{-1} mod N,flag). This is the original
Data.addInverseIntoTarget operation, as proved by its binary encoding.
All prepared auxiliaries are restored to their prescribed fixed basis;
all data, auxiliaries and reference coherences remain in the full state
requirement. Modulus one performs full-frame identity after preparation.
Every live storage key is listed exactly once in the complete Output.

**Resource budget.** Actual zero allocation and every fixed-seed X are charged. The independent
native envelope is two complete corrected EEA envelopes plus the
coefficient-one Gidney accumulation envelope. The strict unit-event depth
is at most 1+auxiliaryWidth(n)+2*C(n)+n*B(n), where C is correctedBound and B is
Gidney.stageEventBound. Resident and owned auxiliary space each contain
3*n+4*size(n)+12 qubits and zero classical bits, including the original
flag. These conservative bounds concern this actual implementation.

**Success.** The classical unit observation has probability one. The
complete independently specified joint state and mandatory borrowed
restoration are proved separately for the same actual run.

**Source.** The shared-register EEA and retained forward state come from
[LYL+26, sec_EEA/sub_regshare.tex:16-26; sec_EEA/sub_4phase.tex:99-128].
Modular addition uses [G17, paper.tex:319-334]. The actual compute-add-dagger
composition and extension from the source prime domain to all positive
moduli and unit residues are project results. Mixed-state interpretation
uses [dW19, qcnotes.tex:5381,5394,5405].
-/
public def problem (modulus : Nat) (modulusPositive : 0 < modulus) :
    Problem (.quantum AlgorithmGate.model .empty)
      (inputContext modulus.size) (outputContext modulus.size) .unit :=
  let width := modulus.size
  let capacity := (width + 6) + (4 * width.size + 5)
  let corrected : Nat := literalNatLeft% literal_correctedBound, width
  let correctedSize : Nat := literalNatLeft% literal_correctedSize, width
  let seedCount : Nat := literalNatRight% InputPreparation.literal_seed_count, modulus
  let alphabet := ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty)
    [.gate .singleQubit, .gate .cnot, .gate .toffoli]
  let forward := ResourcePool.scale corrected alphabet
  let stage : Nat := literalNatLeft% literal_gidneyAccumulateStage, width
  let middle := ResourcePool.scale (width * stage) alphabet
  let preparation := ResourcePool.scale capacity
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.preparation (2 : ℕ+)))
  let seed := ResourcePool.scale seedCount
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit))
  let space := SpacePool.ofCounts [(.quantumSystems 2, 3 * width + 4 * width.size + 12)]
  { Witness := Unit
    valid := fun _ _ => AccumulateTarget.valid modulus
    initialization := fun _ _ _ => True
    accepts := fun _ _ _ _ => True
    successLB := fun _ _ => ⟨1, le_rfl⟩
    states := fun _ _ => [AccumulateTarget.requirement modulus modulusPositive]
    resources :=
      { events := preparation + seed + (forward + (middle + forward))
        resident := space
        auxiliary := space
        codeSize := 2 * capacity + 16 + 3 * correctedSize + width * (2 * stage + 2) }
    quantumTimeLimit := 1 + capacity + (2 * corrected + width * stage) }

private lemma literal_events (modulus : Nat) (positive : 0 < modulus) :
    (problem modulus positive).resources.events = AccumulateResources.events modulus := by
  let width := modulus.size
  let alphabet := ResourcePool.ofList (model := .quantum AlgorithmGate.model .empty)
    [.gate .singleQubit, .gate .cnot, .gate .toffoli]
  let preparation := ResourcePool.scale ((width + 6) + (4 * width.size + 5))
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.preparation (2 : ℕ+)))
  let seed := ResourcePool.scale (literalNatRight% InputPreparation.literal_seed_count, modulus)
    (ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit))
  let joined (corrected stage : Nat) : ResourcePool (.quantum AlgorithmGate.model .empty) :=
    let fwd := ResourcePool.scale corrected alphabet
    let middle := ResourcePool.scale (width * stage) alphabet
    fwd + (middle + fwd)
  have runtime : joined (ForwardResources.correctedBound width)
      (Multiplication.Accumulate.Gidney.stageEventBound width) =
      Accumulate.nativeBudget width := by
    rfl
  have native : joined (literalNatLeft% literal_correctedBound, width)
      (literalNatLeft% literal_gidneyAccumulateStage, width) = Accumulate.nativeBudget width :=
    (congrArg₂ joined (literal_correctedBound width)
      (literal_gidneyAccumulateStage width)).trans runtime
  change preparation + seed +
      joined (literalNatLeft% literal_correctedBound, width)
        (literalNatLeft% literal_gidneyAccumulateStage, width) = _
  rw [native, AccumulateResources.events, AccumulateResources.seedEvents,
    ZeroPreparation.zeroPreparation_uniform_cost AlgorithmGate.model .empty
      (InputPreparation.auxiliaryLayout width) 2 (by intro index; rfl),
    InputPreparation.literal_seed_count]
  rfl

private lemma literal_space (modulus : Nat) (positive : 0 < modulus) :
    (problem modulus positive).resources.resident = AccumulateResources.space modulus.size := by
  change SpacePool.ofCounts _ = _
  ext axis
  cases axis <;> simp [AccumulateResources.space, AccumulateResources.width,
    Execution.OwnedQubits.space,
    SpacePool.spacePool_apply_ofCounts]

private lemma literal_depth (modulus : Nat) (positive : 0 < modulus) :
    (problem modulus positive).quantumTimeLimit = AccumulateResources.depthBound modulus.size := by
  let width := modulus.size
  let formula (corrected stage : Nat) : Nat :=
    1 + ((width + 6) + (4 * width.size + 5)) + (2 * corrected + width * stage)
  have agreement : formula (ForwardResources.correctedBound width)
      (Multiplication.Accumulate.Gidney.stageEventBound width) =
      AccumulateResources.depthBound width := by
    rfl
  change formula (literalNatLeft% literal_correctedBound, width)
      (literalNatLeft% literal_gidneyAccumulateStage, width) = _
  exact (congrArg₂ formula (literal_correctedBound width)
      (literal_gidneyAccumulateStage width)).trans agreement

private lemma literal_size (modulus : Nat) (positive : 0 < modulus) :
    (problem modulus positive).resources.codeSize = codeSizeLimit modulus.size := by
  let width := modulus.size
  let formula (corrected stage : Nat) : Nat :=
    2 * ((width + 6) + (4 * width.size + 5)) + 16 + 3 * corrected + width * (2 * stage + 2)
  have agreement : formula (CorrectedSchedule.codeSize width)
      (Multiplication.Accumulate.Gidney.stageEventBound width) =
      codeSizeLimit width := by
    rfl
  change formula (literalNatLeft% literal_correctedSize, width)
      (literalNatLeft% literal_gidneyAccumulateStage, width) = _
  exact (congrArg₂ formula (literal_correctedSize width)
      (literal_gidneyAccumulateStage width)).trans agreement

/-- The actual prepared native program meets the complete original modular-add inverse contract. -/
@[entrypoint] public theorem main (modulus : Nat) (modulusPositive : 0 < modulus) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate
      (problem modulus modulusPositive) := by
  refine ⟨algorithm modulus, ?_⟩
  constructor
  · intro environment _witness Reference input _valid _initial
    apply le_of_eq
    symm
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro _pair _supported
    trivial
  · intro environment _witness Reference input valid _initial requirement present
    have same : requirement = AccumulateTarget.requirement modulus modulusPositive :=
      List.mem_singleton.mp present
    subst requirement
    exact AccumulateState.accumulateState_requirement_holds
      (runtimeEnvironment := environment) modulus modulusPositive
      (Output.all (outputContext modulus.size) .unit) input valid
  · intro environment _witness Reference input _valid _initial
    change Execution.observeBorrowedAfter (AccumulateRuntime.code modulus) Reference
      ((AccumulateRuntime.code modulus).execute environment Reference
        (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))) =
      Execution.observeBorrowed Reference input.state
    refine (AccumulateState.accumulateState_borrowedRestored
      (runtimeEnvironment := environment) modulus
      (input.state.mapClassical (fun value => (value.1, (value.2, value.1))))).trans ?_
    refine Eq.trans ?_ (Execution.observeBorrowed_mapClassical input.state
      (fun value => (value.1, (value.2, value.1))) (fun _ => rfl))
    apply congrArg (Execution.observeBorrowed Reference)
    exact ExecutionState.executionState_mapClassical_congr_decision _ _ _
      (fun _ => rfl) _ _
  · intro _environment _witness _Reference _input _valid _initial path _supported
    rw [literal_events]
    exact AccumulateResources.accumulateResources_events modulus path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    rw [literal_space]
    exact AccumulateResources.accumulateResources_resident modulus path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    change _ ≤ (problem modulus modulusPositive).resources.resident
    rw [literal_space]
    exact AccumulateResources.accumulateResources_auxiliary modulus path
  · intro _environment _witness _Reference _input _valid _initial path _supported
    apply (Circuit.quantumTime_le_unitDepth _ _).trans
    rw [literal_depth]
    exact AccumulateResources.accumulateResources_depth modulus path
  · rw [literal_size]
    exact algorithm_codeSize_le modulus

end

end QuantumAlg.MAU.Inversion
