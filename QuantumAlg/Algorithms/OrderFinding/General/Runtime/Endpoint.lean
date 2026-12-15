/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Space
public import QuantumAlg.Core.Execution.Input
public import QuantumAlg.Algorithms.OrderFinding.Oracle
public import QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed
public import QuantumAlg.Util.Classical.Modular.Basic
public import QuantumAlg.Util.Order.Finding
public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Size
public import QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Success
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Validity
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Restoration
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Space
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Resources
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Size
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Measure.Distribution

/-! # The source order-finding contract on an actual borrowed modulus and base -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

noncomputable section

open QuantumAlg.Execution

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

/-- The actual frame holds the complete stored modulus and the original canonical base. -/
@[reducible] public def inputContext (width : Nat) : RuntimeCtx .quantum := pre width

/-- Both original borrowed words coexist with the real measurements and recovered output. -/
@[reducible] public def resultContext (t width : Nat) : RuntimeCtx .quantum := post t width

/-- The public result remains the same optional widened order word. -/
@[expose, reducible] public def resultShape (t : Nat) : CShape := .option (.unsignedWord (t + 1))

/-- The original two words are checked on every supported caller block. -/
public def SourceInputs {N x r t width : Nat} (source : OrderFinding.Input N x r)
    (access : ModExpOracleAccess N x t width)
    (state : ExecutionState (Store (inputContext width)) (inputContext width).register) : Prop :=
  HasSourceInputs source access state

/-- Only the phase width and word capacity determine the fixed sampler and recovery code. -/
@[reducible] public def algorithm (t width : Nat) :
    Algorithm (Sampling.Native.Framed.model t width)
      (inputContext width) (resultContext t width) (resultShape t) where
  run := run t width

public lemma sourceAccess {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    ModExpOracleAccess spec.modulus x t width where
  modulus_pos := by have := spec.two_le; omega
  register_fits := spec.le_capacity

/-- The original totient lower bound for the actual recovered order. -/
public def successLB (order : Nat) : ProbabilityLowerBound where
  value := ENNReal.ofReal (orderFindingOutputSuccessLowerBound order)
  le_one := by
    apply ENNReal.ofReal_le_one.mpr
    unfold orderFindingOutputSuccessLowerBound
    cases order with
    | zero => simp
    | succ order =>
      have ceiling : (Nat.totient (order + 1) : ℝ) ≤ (order + 1 : Nat) := by
        exact_mod_cast Nat.totient_le (order + 1)
      have positive : 0 < 3 * ((order + 1 : Nat) : ℝ) := by positivity
      apply (div_le_one positive).2
      linarith

/-- Admissibility binds the unchanged oracle to the actual borrowed modulus and base.

**Input.**
- The algorithm depends only on the phase width $t>0$ and target width $w$.
  The modulus satisfies $2\le N\le 2^w$ and $N^2\le 2^t<2N^2$. The natural
  base $x$ is coprime to $N$. The witness is its least positive order $r$
  modulo $N$.
- Every positive caller block supplies $N$ in a borrowed $(w+1)$-bit word
  and $x\bmod N$ in a borrowed $w$-bit residue. The quantum oracle implements
  the prescribed modular exponentiation. All external references are admitted.
**Output.**
- Acceptance requires the optional $(t+1)$-bit word to contain the true order
  $r$. Both borrowed words and their joint correlations with the reference
  are restored. There is no additional final-state requirement.
**Resource budget.**
- Write $c=\binom{t}{2}$ and $f=\lfloor t/2\rfloor$. The sampler allows
  $t+w$ preparations, $2t+3c$ single-qubit gates, $2c+3f$ CNOTs, one oracle
  call, $t$ measurements and one bit pack. Recovery charges initialization,
  $2(t+1)$ candidate visits with modular checks and selection, and final packing.
- Both space budgets allow $t+w$ qubits. For the admitted widths $t\le 2w$,
  auxiliary space allows $12t+10w+17$ classical bits and resident space allows
  $12t+11w+17$. Direct reads of the stored modulus save a copy in recovery.
- Quantum time is bounded by the sample unit depth $2t+5c+7$ plus
  $4(t+1)+4+2(t+1)(15+6(t+1))$ for recovery. The complete syntax limit is
  $22t^2+122t+44f+207$.
**Success.**
- The probability of returning $r$ is at least $\varphi(r)/(3r)$, where
  $\varphi$ is Euler's totient.
**Source.**
- [Sho95, source.tex:1183-1185,1617-1635,1647-1658] gives the sampling range,
  continued-fraction recovery and totient bound. The finite recovery and
  resource limits are derived for this implementation.
-/
@[expose] public def problem {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    Problem (Sampling.Native.Framed.model t width)
      (inputContext width) (resultContext t width) (resultShape t) where
  Witness := Nat
  valid := fun environment order state =>
    ∃ actual : OrderFinding.Input spec.modulus x order,
      environment.quantum = OrderFinding.Native.interpretation (sourceAccess spec x t) ∧
      SourceInputs actual (sourceAccess spec x t) state ∧
      0 < t ∧ spec.modulus ^ 2 ≤ 2 ^ t ∧ 2 ^ t < 2 * spec.modulus ^ 2
  initialization := fun _ _ _ => True
  accepts := fun _ order _ output =>
    output = .optionSome (CShape.wordOfNat (t + 1) order)
  successLB := fun _ order => successLB order
  states := fun _ _ => []
  resources :=
    { events := eventBudget t width
      resident := residentSpaceBudget t width
      auxiliary := spaceBudget t width + (inputContext width).auxiliarySpace
      codeSize := codeSize t }
  quantumTimeLimit := depthBudget t width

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

attribute [local irreducible] AlgorithmRun.executionDistribution Circuit.pathFintype

private lemma measured_public_output (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register} (input : OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (event : Set (resultShape t).Value) :
    ((algorithm t width).relationalDistribution environment input).toOuterMeasure
      (Prod.snd ⁻¹' event) =
      ((run t width).outputDistribution environment input).toOuterMeasure event :=
  output_measure_eq (run t width) environment input event

private lemma actual_order_success {N x r t width : Nat}
    (source : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register} (input : OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (valid : HasSourceInputs source access input.caller.localState)
    (lower : N ^ 2 ≤ 2 ^ t) (upper : 2 ^ t < 2 * N ^ 2) :
    (successLB r).value ≤
      ((algorithm t width).relationalDistribution
        (Sampling.Native.environment access) input).toOuterMeasure
        {pair | pair.2 = .optionSome (CShape.wordOfNat (t + 1) r)} := by
  let env := Sampling.Native.environment access
  let event : Set (resultShape t).Value :=
    {output | output = .optionSome (CShape.wordOfNat (t + 1) r)}
  have projection := measured_public_output t width env input event
  have success := output_successProbability_ge source access input valid lower upper
  exact success.trans_eq projection.symm

private lemma actual_restoration (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register} (input : OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference) :
    (run t width).RestoresBorrowed environment input := by
  let enter := fun value : Store (pre width) × (Sampling.Native.Framed.model t width).HiddenState =>
    (value.1, (value.2, value.1))
  have restored := code_borrowedRestored t width environment (input.state.mapClassical enter)
  have original := Execution.observeBorrowed_mapClassical input.state enter (fun _ => rfl)
  change (code t width).BorrowedRestored Reference input.state
    ((code t width).execute environment Reference (input.state.mapClassical enter))
  unfold Circuit.BorrowedRestored at restored ⊢
  rw [restored]
  refine Eq.trans ?_ original
  apply congrArg (Execution.observeBorrowed Reference)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

private lemma admitted_phase_fits {width t : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (upper : 2 ^ t < 2 * spec.modulus ^ 2) : t ≤ 2 * width := by
  have squared : spec.modulus ^ 2 ≤ (2 ^ width) ^ 2 :=
    Nat.pow_le_pow_left spec.le_capacity 2
  have widthPower : (2 ^ width) ^ 2 = 2 ^ (2 * width) := by rw [← pow_mul, Nat.mul_comm]
  have ceiling : 2 * spec.modulus ^ 2 ≤ 2 ^ (2 * width + 1) := by
    calc
      _ ≤ 2 * (2 ^ width) ^ 2 := Nat.mul_le_mul_left 2 squared
      _ = 2 ^ (2 * width + 1) := by
        rw [widthPower, pow_succ (2 : Nat) (2 * width), Nat.mul_comm]
  have fits := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (upper.trans_le ceiling)
  omega

/-- The same stored-input execution establishes success, restoration and every literal budget. -/
public lemma algorithm_solves {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    Algorithm.Solves (algorithm t width) (problem spec x t) := by
  constructor
  · intro environment order Reference input valid _
    rcases valid with ⟨source, original, admitted, _, lower, upper⟩
    have same := Sampling.Native.environment_eq_of_quantum (sourceAccess spec x t)
      environment original
    subst environment
    have completed := @actual_order_success spec.modulus x order t width source
      (sourceAccess spec x t) Reference input admitted lower upper
    exact completed
  · intro _ _ _ _ _ _ requirement present
    exact False.elim (List.not_mem_nil present)
  · intro environment _ _ input _ _
    exact actual_restoration t width environment input
  · intro _ _ _ _ _ _ path _
    exact code_events_le t width path
  · intro _ _ _ _ valid _ path _
    rcases valid with ⟨_, _, _, _, _, upper⟩
    exact code_resident_le t width (admitted_phase_fits spec upper) path
  · intro _ _ _ _ _ _ path _
    exact code_auxiliary_le t width path
  · intro _ _ _ _ _ _ path _
    exact (Circuit.quantumTime_le_unitDepth (code t width) path).trans (code_depth_le t width path)
  · exact code_size_le t width

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
