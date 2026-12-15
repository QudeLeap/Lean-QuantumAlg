/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Util.Entrypoint.Bootstrap
public import QuantumAlg.Algorithms.EllipticCurve.DLP.Real
public import QuantumAlg.Algorithms.EllipticCurve.DLP.Real.Results
public import QuantumAlg.Algorithms.EllipticCurve.DLP.CalibratedProgram
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Allocation
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Failure
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Calibrated
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Protocol
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Size
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Scalar
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Event.Syntax
import all QuantumAlg.Algorithms.Factoring.Common
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Probability.Model

/-!
# Original-input declared ECDLP with complete execution and scalar resources

The one named algorithm allocates its own bank, executes every original native
sampling and checked-recovery round, and packs the retained optional result once.
Its ordinary public theorem includes calibrated success, complete final state,
borrowed restoration, actual quantum time and all seven scalar resources.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP

noncomputable section

open Canonical.QueryModel Canonical.QueryModel.Recovery

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Original affine public ECDLP inputs with the actual complete declared execution.

**Input.** A prime-field curve with the original $p > 3$ assumptions, affine
points $P,Q$, prime subgroup order $r$, and $Q$ in the subgroup of $P$. The
certified increasing order expansion has at least one term, including powers
of two. Ordinary opaque access acts on the full identity-inclusive point bank.
The well-formed rational failure target satisfies $0 < eta <= 1$. Every
reference extension of the original classical point inputs is admitted; the
caller supplies no candidate, secret scalar or prepared quantum bank.
**Output.** An optional canonical scalar below $r$ multiplying $P$ to $Q$.
All original points, measured cells and recovery destinations survive. Every
result fiber has the fixed zero owned bank and restored borrowed correlations.
**Resource budget.** Put $f = ceil(log_2 p)$, $t = ceil(log_2(12r))$,
$W = 2t+1+2f$, and $C = 42t+t(248f+644)+119$. The original logarithmic failure
calibration chooses $k$ actual rounds. Put
$S = 2W+1+22t+2(t+3 choose(t,2))$,
$D = 6t+2(2 choose(t,2)+3 floor(t/2))$, and $M = 2W+2t$.
The same full run has at most $kS$ single-qubit events, $kD$ CNOTs, zero
Toffolis, $k$ ordinary opaque queries, $kM$ two-dimensional measurements,
$W$ initial preparation events and $kC+1$ classical instructions. Both complete
physical resets are charged in every round. For $c(u)=(u+1)(2(u+1)+1)+3$,
put $B=max(25t+9c(t)+16,27f+9c(f)+15)$. Resident storage is bounded by $W$
qubits and $B+6f+4t+8$ classical bits; auxiliary storage by $W$ qubits and
$B+2f+4t+6$ classical bits. Other quantum dimensions have zero allowance.
Quantum time is at most $W+k(S+D+1+M+C)+1$. The same conservative
allowance also bounds chronological depth when every native event costs one.
**Success.** The accepted event has probability at least $1-eta$ for every
admitted normalized input and arbitrary reference extension. Success, full
state, restoration and every resource observation belong to the same run.
**Source.** [PZ03, ecc.tex:448-462,525-640]; [Sho95, source.tex:1704-1740];
[SV24, Uniform.tex:622-664,775-805,996-1024]; [RNSL17, ECDLP.tex:483-510,649-709].
Native event allowances are proved from the actual implementation, not asserted
as constants supplied by these papers.
-/
@[expose] public def problem (I : ECDLPInstance E)
    (_expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) (wellFormed : budget.WellFormed) :
    Problem (Sampling.executionModel I) (Sampling.pre I) (Recovery.post I)
      (.option (.unsignedWord (scalarWidth I))) :=
  let count := Canonical.retryCountForBudget I budget
  let field := Nat.clog 2 p
  let width := Nat.clog 2 (12 * I.subgroupOrder)
  let allowance := declaredECCEvents% events I field width count
  let samples := width + width
  let reset := 8 * (samples + (1 + 2 * field)) + 1
  let sampling := 27 + 82 * width + 44 * (width * width + 4 * width + 2 * (width / 2) + 4)
  let attempt := width * (272 * field + 1672) + 274
  { Witness := FiniteCyclicDLP.Canonical.Probability.SecretInput (Canonical.problem I)
    valid := fun environment _ state => Sampling.Admissible I environment ∧ inputDomain I state
    initialization := fun _ _ _ => True
    accepts := fun _ _ _ result => wholeAccepts I result
    successLB := fun _ _ => ⟨budget.successThreshold, failureThreshold_le_one budget wellFormed⟩
    states := fun _ _ => [wholeStateRequirement I]
    resources :=
      { events := allowance
        resident := declaredECCResident% field width
        auxiliary := declaredECCAuxiliary% field width
        codeSize := 2 * samples + 25 +
          count * (5 + 2 * reset + sampling + 2 * samples + attempt + 3) }
    quantumTimeLimit := declaredECCTime% field width count }

/-- The original paid algorithm satisfies the public input and output contract. -/
private lemma rational_complete_correct (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) (wellFormed : budget.WellFormed) :
    (algorithm I expansion budget).Solves (problem I expansion budget wellFormed) := by
  let original := (algorithm_solves_with_bounds I expansion budget wellFormed).1
  let nontrivial := I.subgroupOrder_prime.two_le
  let count := Canonical.retryCountForBudget I budget
  refine { original with events := ?_, resident := ?_, auxiliary := ?_, time := ?_ }
  · intro environment witness Reference supplied valid initialized path supported
    have prior := original.events environment witness Reference supplied valid initialized
      path supported
    have wider := originalEvents_le_width I expansion nontrivial count
    exact prior.trans (wider.trans_eq (declaredECCEvents% equality I (Nat.clog 2 p)
      (Nat.clog 2 (12 * I.subgroupOrder)) count))
  · intro _ _ _ _ _ _ path _
    exact (code_space_le_literal I expansion nontrivial count path).1
  · intro _ _ _ _ _ _ path _
    exact (code_space_le_literal I expansion nontrivial count path).2
  · intro _ _ _ _ _ _ path _
    exact code_quantumTime_le_literal I expansion nontrivial count path

/-- The calibrated original ECDLP program solves the complete input and output problem. -/
@[entrypoint]
public theorem main (I : ECDLPInstance E)
    (expansion : FiniteCyclicDLP.OrderExpansion I.subgroupOrder)
    (budget : Factoring.FailureBudget) (wellFormed : budget.WellFormed) :
    ∃ candidate : Algorithm (Sampling.executionModel I) (Sampling.pre I) (Recovery.post I)
        (.option (.unsignedWord (scalarWidth I))),
      candidate.Solves (problem I expansion budget wellFormed) :=
  ⟨algorithm I expansion budget, rational_complete_correct I expansion budget wellFormed⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP
