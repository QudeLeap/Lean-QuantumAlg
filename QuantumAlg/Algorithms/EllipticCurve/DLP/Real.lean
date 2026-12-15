/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Util.Entrypoint.Bootstrap
public import QuantumAlg.Algorithms.EllipticCurve.DLP.Real.Execution
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Real.Execution

public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Protocol
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Protocol
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Depth
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.First.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Round.Schedule
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Completion
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Allocation
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Failure
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Protocol
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Size
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Scalar
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Literal.Event.Syntax
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Probability.Model
import all QuantumAlg.Core.Execution.Classical.Predicate
import all QuantumAlg.Core.Execution.Restart
import all QuantumAlg.Core.Execution.Input.Successor
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Core.Execution.Circuit.Reassociation
public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Depth
public import QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Peripheral
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Real.Scalar
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Spec
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.ClassicalSpace
import all QuantumAlg.Algorithms.EllipticCurve.DLP.QueryModel.Recovery.Scalar.Peripheral
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Layout.Curve
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Amplification.Model

/-!
# Full declared ECDLP recovery at arbitrary positive real failure targets

The public order determines its own certified preparation expansion. One
complete named execution supplies success, all output/reference fibers,
borrowed restoration, complete-run quantum time and the original scalar resources.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.RealTarget

noncomputable section
open Canonical.QueryModel Canonical.QueryModel.Recovery
variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- Original point inputs and real failure target for one complete declared ECDLP execution.

**Input.** A prime-field short Weierstrass curve, a known point of known prime
order, a known nonidentity point in its subgroup, and a positive real failure
target. The input includes the ordinary group-action oracle and every external
reference extension of the original classical points. No prepared bank,
secret scalar or preparation expansion is supplied by the caller.
**Output.** An optional canonical scalar multiplying the base to the target,
with all measured cells retained, the owned bank reset to zero, and every
borrowed correlation restored in the complete returned state.
**Resource budget.** At widths f=ceil(log2 p), t=ceil(log2(12r)) and the direct
logarithmic repeat count k, the run uses 2t+2f+1 qubits, k queries,
k(2t^2+4t+6 floor(t/2)) CNOTs and k(3t^2+25t+4f+3) single-qubit gates.
Quantum time is bounded by the independent complete-run formula
`Scalar.wholeRunEvents f t k`. Classical memory is at most
max(18t^2+70t+70,18f^2+72f+69)+6f+4t+8 bits; classical work is at most
k(248ft+686t+119)+1 operations. The full mixed chronological execution,
both actual resets per round, preparation and readout remain accounted.
**Success.** Recovery succeeds with probability at least 1-eta. A unit
failure target selects a genuine zero-round initialization-and-packing run.
**Source.** [PZ03, ecc.tex:448-462,525-640]; [Sho95, source.tex:1704-1740];
[SV24, Uniform.tex:622-664,775-805,996-1024]; [RNSL17, ECDLP.tex:483-510,649-709].
-/
@[expose] public def problem (I : ECDLPInstance E)
    (η : Real) (positive : 0 < η) :
    Problem (Sampling.executionModel I) (Sampling.pre I) (Recovery.post I)
      (.option (.unsignedWord (scalarWidth I))) :=
  let count := realRepetitionCount I η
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
    successLB := fun _ _ => ⟨ENNReal.ofReal (1 - η), ENNReal.ofReal_le_one.mpr
      (sub_le_self 1 positive.le)⟩
    states := fun _ _ => [wholeStateRequirement I]
    resources :=
      { events := allowance
        resident := declaredECCResident% field width
        auxiliary := declaredECCAuxiliary% field width
        codeSize := 2 * samples + 25 +
          count * (5 + 2 * reset + sampling + 2 * samples + attempt + 3) }
    quantumTimeLimit := declaredECCTime% field width count }

/-- The actual initialized run meets the full original input/output contract. -/
private lemma complete_correct (I : ECDLPInstance E)
    (η : Real) (positive : 0 < η) :
    (algorithm I η).Solves (problem I η positive) := by
  let expansion := sourceExpansion I
  let nontrivial := I.subgroupOrder_prime.two_le
  let count := realRepetitionCount I η
  let original := realWholeAlgorithm_solves I expansion nontrivial η positive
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

/-- One complete execution solves the independent original real-target ECDLP problem. -/
@[entrypoint precision:=[η]]
public theorem main (I : ECDLPInstance E)
    (η : Real) (positive : 0 < η) :
    ∃ candidate, Algorithm.Solves (allowAllocation := true) candidate (problem I η positive) :=
  ⟨algorithm I η, complete_correct I η positive⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.RealTarget
