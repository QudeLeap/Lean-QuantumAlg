/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Predicate
public import QuantumAlg.Core.Algorithm.Solves
public import QuantumAlg.Algorithms.OrderFinding.Exact.Native.Resources
public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
public import QuantumAlg.Algorithms.OrderFinding.Native
public import QuantumAlg.Util.Order.Finding
public import QuantumAlg.Core.Execution.Input
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Distribution
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Validity
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Measure.Distribution

/-! # Exact-grid order finding on the original two borrowed inputs -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime

noncomputable section

open QuantumAlg.Execution
open OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint (pre HasSourceInputs)

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

/-- Exact sampling holds the same actual modulus and canonical borrowed base. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum := pre width

/-- The same original borrowed values remain alongside the exact index result. -/
@[reducible] public def resultContext (t width : Nat) : RuntimeCtx .quantum := post t width

/-- Both original words are checked on every supported input block. -/
public def SourceInputs {N x r t width : Nat} (source : OrderFinding.Input N x r)
    (access : ModExpOracleAccess N x t width)
    (state : ExecutionState (Store (inputContext width)) (inputContext width).register) : Prop :=
  HasSourceInputs source access state

/-- The exact entry charges the actual sampled storage and the two untouched input words. -/
public def residentAllowance (t width : Nat) : SpacePool .quantum := residentBudget t width

/-- The unchanged inputs keep their borrowed role in the exact entry. -/
public def auxiliaryAllowance (t width : Nat) : SpacePool .quantum := auxiliaryBudget t width

/-- Count both decoder arms and the complete actual sampler. -/
public def codeSizeAllowance (t : Nat) : Nat := codeSize t

/-- Execute the sampler and stored decoder determined only by the public geometry. -/
public def algorithm (t width : Nat) :
    Algorithm (Sampling.Native.Framed.model t width)
      (inputContext width) (resultContext t width) (.unsignedWord t) where
  run := run t width

/-- The dyadic assumption and original borrowed words bind the source interpretation.

**Input.**
- The algorithm depends only on the phase width $t>0$ and target width $w$.
  For $2\le N\le 2^w$ and a natural base $x$ coprime to $N$, the witness
  gives the least positive order $r$ of $x$ modulo $N$ and certifies capacity.
  The exact grid requires $r\mid 2^t$.
- Every positive caller block contains $N$ in a borrowed $(w+1)$-bit word and
  $x\bmod N$ in a borrowed $w$-bit residue. The quantum oracle must implement
  the prescribed modular exponentiation. All external references are admitted.
**Output.**
- The retained $t$-bit index must equal $j(2^t/r)$ for some $0\le j<r$.
  Both borrowed words and their joint correlations with the reference are
  restored. There is no additional final-state requirement.
**Resource budget.**
- Write $c=\binom{t}{2}$ and $f=\lfloor t/2\rfloor$. The sampler allows
  $t+w$ preparations, $2t+3c$ single-qubit gates, $2c+3f$ CNOTs, one oracle
  call, $t$ measurements and one bit pack. Decoding adds at most one shift
  and one increment per bit.
- Both space budgets allow $t+w$ qubits. The auxiliary limit is $3t$
  classical bits and the resident limit is $3t+2w+1$ classical bits.
- Quantum time is bounded by the sample unit depth
  $2t+5c+4+3\mathbf{1}_{t\ge 2}$ plus $2t$ for decoding.
  The syntax limit $22t^2+100t+44f+110$ counts both decoder arms.
**Success.**
- The measured index lies on the exact grid with probability one.
**Source.**
- [dW19, qcnotes.tex:2243-2251] derives the grid for a period dividing the
  Fourier modulus. The decoder and resource limits are specific to this run.
-/
@[expose] public def problem (N x t width : Nat) :
    Problem (Sampling.Native.Framed.model t width)
      (inputContext width) (resultContext t width) (.unsignedWord t) where
  Witness := NativeEndpoint.Witness N x t width
  valid := fun environment witness state =>
    ∃ source : OrderFinding.Input N x witness.order,
      SourceInputs source witness.access state ∧
      environment.quantum = OrderFinding.Native.interpretation witness.access ∧
      0 < t ∧ witness.order ∣ 2 ^ t
  initialization := fun _ _ _ => True
  accepts := fun _ witness _ output => NativeEndpoint.SuccessfulOutcome witness.order output
  successLB := fun _ _ => ⟨1, le_rfl⟩
  states := fun _ _ => []
  resources :=
    { events := NativeEndpoint.eventBudget t width
      resident := residentAllowance t width
      auxiliary := auxiliaryAllowance t width
      codeSize := codeSizeAllowance t }
  quantumTimeLimit := NativeEndpoint.depthBudget t width

private lemma borrowed (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register} (input : OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference) :
    (run t width).RestoresBorrowed environment input := by
  let enter := fun value : Store (pre width) × (Sampling.Native.Framed.model t width).HiddenState =>
    (value.1, (value.2, value.1))
  have restored := runtimeExact_borrowedRestored t width environment
    (input.state.mapClassical enter)
  have original := Execution.observeBorrowed_mapClassical input.state enter (fun _ => rfl)
  change (run t width).code.BorrowedRestored Reference input.state
    ((run t width).code.execute environment Reference (input.state.mapClassical enter))
  unfold Circuit.BorrowedRestored at restored ⊢
  rw [restored]
  refine Eq.trans ?_ original
  apply congrArg (Execution.observeBorrowed Reference)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

private lemma output_measure_eq {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {out : CShape} {allocation : Bool}
    (run : AlgorithmRun model pre post out allocation) (environment : model.Environment)
    {R : Register} (input : OracleInput model.classicalOracles pre R)
    (event : Set out.Value) :
    (run.relationalDistribution environment input).toOuterMeasure
        (Prod.snd ⁻¹' event) = (run.outputDistribution environment input).toOuterMeasure event := by
  simp only [AlgorithmRun.relationalDistribution, AlgorithmRun.outputDistribution,
    PMF.toOuterMeasure_map_apply]
  rfl

private lemma actual_success (N x t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    (witness : NativeEndpoint.Witness N x t width) {Reference : Register}
    (input : OracleInput (Sampling.Native.Framed.model t width).classicalOracles
      (pre width) Reference) (source : OrderFinding.Input N x witness.order)
    (represented : SourceInputs source witness.access input.caller.localState)
    (canonical : environment.quantum = OrderFinding.Native.interpretation witness.access)
    (positive : 0 < t) (dyadic : witness.order ∣ 2 ^ t) :
    ((algorithm t width).relationalDistribution environment input).toOuterMeasure
      {pair | NativeEndpoint.SuccessfulOutcome witness.order pair.2} = 1 := by
  let event : Set (CShape.unsignedWord t).Value :=
    {output | NativeEndpoint.SuccessfulOutcome witness.order output}
  have projection := output_measure_eq (algorithm t width).run environment input event
  have result := runtimeExact_successProbability_eq_one witness.access source
    positive dyadic environment canonical input represented
  exact projection.trans result

/-- The original probability-one claim holds on the exact grid for the same actual program. -/
public lemma algorithm_solves (N x t width : Nat) :
    Algorithm.Solves (algorithm t width) (problem N x t width) := by
  constructor
  · intro environment witness Reference input admitted _
    rcases admitted with ⟨source, represented, canonical, positive, dyadic⟩
    have result := actual_success N x t width environment witness input source
      represented canonical positive dyadic
    exact le_of_eq result.symm
  · intro _ _ _ _ _ _ requirement present
    exact False.elim (List.not_mem_nil present)
  · intro environment _ _ input _ _
    exact borrowed t width environment input
  · intro _ _ _ _ _ _ path _
    exact runtimeExact_events_le t width path
  · intro _ _ _ _ _ _ path _
    exact runtimeExact_resident_le t width path
  · intro _ _ _ _ _ _ path _
    exact runtimeExact_auxiliary_le t width path
  · intro _ _ _ _ _ _ path _
    exact (Circuit.quantumTime_le_unitDepth (run t width).code path).trans
      (runtimeExact_depth_le t width path)
  · exact runtimeExact_codeSize_le t width

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
