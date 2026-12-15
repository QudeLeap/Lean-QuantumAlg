/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Solves
public import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Algorithm
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Context
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Algorithm
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.State
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Success
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Recovery.Contract
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.StaticSize
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Caps
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Literal
meta import QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Events.Literal
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.RunLimits
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Endpoint.Space
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # A single three-round common P-256 window algorithm -/

namespace QuantumAlg.EllipticCurve.P256LogicalResources

noncomputable section

open Execution P256 P256.Measured P256.Measured.Window
open PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

/-- Certified P-256 ECDLP on one borrowed canonical record.

**Input.**
- A 2,052-bit record containing the standard modulus, coefficients, affine
  base point, public key and subgroup order. A witness identifies the
  certified instance on every positive caller block. All reference extensions
  of the admitted input are allowed.
**Output.**
- An optional 260-bit word. An accepted scalar lies below the original
  subgroup order and satisfies the original public point equation.
**Resource budget.**
- The paid run includes fresh offsets, table preparation, the measured
  window operations, checked retries and final cleanup. It uses at most
  854 logical qubits and 83,911,997 auxiliary classical bits. Its resident
  classical allowance of 83,914,049 bits includes the borrowed record. Its native
  gate limits are 99,272,733,288 Toffoli, 81,134,896,044 CNOT and
  25,700,867,624 single-qubit gates, with quantum time at most 171,185,448,791.
  The run allows at most 215,432 measurements and 854 preparations.
**Success.**
- The success probability is at least 99 percent. The proof gives the
  stronger 124/125 bound for the three actual checked attempts. Every result
  retains a zeroed owned bank and preserves the borrowed input jointly with
  the caller's reference.
**Source.**
- [PZ03, ecc.tex:448-556] supplies the group shift and measured Fourier
  construction. The concrete window limits and three-round success bound
  are project derivations for this execution. -/
public def problem :
    Problem (.quantum AlgorithmGate.model .empty BitWord.model) Pre Post OutputShape where
  Witness := DomainParameters.PublicKeyInstance
  valid := fun _ I => endpointDomain I
  initialization := fun _ _ _ => True
  accepts := fun _ I _ output => Window.Recovery.AcceptedOutput I output
  successLB := fun _ _ => LogicalResources.successLowerBound ((1 : ℝ) / 100)
  states := fun _ _ => [Window.zeroRequirement]
  resources := {
    events := literalP256Events% events
    resident := SpacePool.ofCounts
      [(.classicalBits, 83914049), (.quantumSystems 2, 854)]
    auxiliary := SpacePool.ofCounts
      [(.classicalBits, 83911997), (.quantumSystems 2, 854)]
    codeSize := 11018545400688 }
  quantumTimeLimit := 171185448791

private lemma problem_event_budget :
    problem.resources.events = Window.EventLedger.scopedLiteralBudget :=
  Window.EventLedger.scopedLiteralBudget_eq.symm

private lemma candidate_success_floor : 1 - ENNReal.ofReal ((1 : ℝ) / 100) ≤
    ENNReal.ofReal ((124 : ℝ) / 125) := by
  rw [← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (show (0 : ℝ) ≤ 1 / 100 by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

attribute [local irreducible] Circuit.resourcePool

private lemma endpoint_distribution_eq
    (environment : endpointModel.Environment) {R : Register} (input : OracleInput .empty Pre R) :
    endpointRun.relationalDistribution environment input =
      Window.algorithm.relationalDistribution environment input :=
  rfl

private lemma accepted_run_mass_eq
    (environment : endpointModel.Environment) (I : problem.Witness)
    {joint : PMF (Store endpointPre × endpointShape.Value)}
    {observed : PMF (Store Pre × OutputShape.Value)} (same : joint = observed) :
    joint.toOuterMeasure {pair | Window.Recovery.AcceptedOutput I pair.2} =
      observed.toOuterMeasure {pair | problem.accepts environment I pair.1 pair.2} := by
  subst observed
  rfl

private lemma candidate_solves : Window.algorithm.Solves problem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro environment witness Reference supplied valid _initialized
    have bound := endpoint_threeRounds witness environment supplied valid
    have same := endpoint_distribution_eq environment supplied
    have success := bound.trans_eq (accepted_run_mass_eq environment witness same)
    exact candidate_success_floor.trans success
  · intro environment _witness Reference supplied _valid _initialized requirement member
    change requirement ∈ [Window.zeroRequirement] at member
    rcases List.mem_singleton.mp member with rfl
    exact endpoint_zero_requirement environment supplied
  · intro environment _witness Reference supplied _valid _initialized
    exact endpoint_restoresBorrowed environment supplied
  · intro _environment _witness _Reference _supplied _valid _initialized path _supported
    rw [problem_event_budget]
    exact Window.EventLedger.scoped_literal_events endpointPre endpointEmpty endpointInput path
  · intro _environment _witness _Reference _supplied _valid _initialized path _supported
    exact (endpoint_classical_space_le path).1
  · intro _environment _witness _Reference _supplied _valid _initialized path _supported
    exact (endpoint_classical_space_le path).2
  · intro _environment _witness _Reference _supplied _valid _initialized path _supported
    exact p256_scoped_three_round_time_bound endpointPre endpointEmpty .empty endpointInput path
  · exact endpoint_static_size_le

/-- The common sparse window algorithm solves the fixed problem on every admitted caller input. -/
@[entrypoint]
public theorem main :
    ∃ candidate : Algorithm (.quantum AlgorithmGate.model .empty BitWord.model)
        Pre Post OutputShape, candidate.Solves problem :=
  ⟨Window.algorithm, candidate_solves⟩

end

end QuantumAlg.EllipticCurve.P256LogicalResources
