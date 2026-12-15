/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Problem
public import QuantumAlg.Core.Algorithm.Solves
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.Equation
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Budget
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Caller
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Calibration
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Success
import QuantumAlg.Util.Entrypoint.Bootstrap

/-! # A measured elliptic-curve discrete logarithm algorithm generated for a public prime -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse.Source
  (solves_window_input calibrated_window_success sparse_scoped_checked)

/-- A discrete logarithm problem with a fixed prime and a borrowed curve record.

**Input.**
- A short Weierstrass curve over the specified prime field, an affine generator of
  known prime order and an affine target in its subgroup. All positive input blocks
  encode the same mathematical instance. The caller may keep a joint reference.
**Output.**
- An optional scalar below the subgroup order satisfying the original point equation.
**Resource budget.**
- The generated arithmetic depends on the public prime and capacities. The budget
  includes the paid order comparison, bounded classical scan, fresh random offsets,
  window measurements, recovery, verification, resets and packing when executed.
- Resident space includes the borrowed record. Auxiliary space counts the workspace.
  Quantum time covers the entire run. The code size counts every stored branch.
**Success.**
- At least one minus the requested positive failure probability. Zero rounds suffice
  for a target of at least one. The owned bank ends in zero on every outcome.
  The borrowed record and reference are jointly restored.
**Source.**
- [PZ03, ecc.tex:448-556] for the elliptic-curve group action and Fourier sampling.
-/
public def problem (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) :
    Problem (.quantum AlgorithmGate.model .empty BitWord.model)
      (Execution.inputContext w s) (Execution.outputContext w s (rounds failure))
      (.option (.unsignedWord (s + 4))) where
  Witness := ClassicalRoutines.EllipticCurve.Input.Witness w s
  valid := fun _ witness => FixedPrime.domain (FixedPrime.Field.mk p w prime large fits) s witness
  initialization := fun _ _ _ => True
  accepts := fun _ witness _ => solves_window_input witness
  successLB := fun _ _ => successLowerBound failure
  states := fun _ _ => [FixedPrime.zeroRequirement
    (FixedPrime.Field.mk p w prime large fits) s (rounds failure)]
  resources := FixedPrime.budget (FixedPrime.Field.mk p w prime large fits) s (rounds failure)
  quantumTimeLimit := FixedPrime.quantumTime
    (FixedPrime.Field.mk p w prime large fits) s (rounds failure)

private lemma complete_correct (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) (positive : 0 < failure) :
    (algorithm p w s failure prime large fits).Solves
      (problem p w s failure prime large fits) where
  success := by
    intro env witness R input valid _
    exact (calibrated_window_success positive).trans
      (FixedPrime.quarter_success_of_law
        (FixedPrime.Field.mk p w prime large fits) s env input witness valid
        sparse_scoped_checked (rounds failure))
  states := by
    intro env _ R input _ _ requirement member
    change requirement ∈ [FixedPrime.zeroRequirement (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure)] at member
    rcases List.mem_singleton.mp member with rfl
    exact FixedPrime.output_requirement (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure) env input
  borrowed := fun env _ _ input _ _ =>
    FixedPrime.restores (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure) env input
  events := fun _ _ _ _ _ _ path _ =>
    FixedPrime.all_events (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure) path
  resident := fun _ _ _ _ _ _ path _ =>
    FixedPrime.resident_le (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure) path
  auxiliary := fun _ _ _ _ _ _ path _ =>
    FixedPrime.auxiliary_le (FixedPrime.Field.mk p w prime large fits) s
      (rounds failure) path
  time := fun _ _ _ _ _ _ path _ =>
    (FixedPrime.native_bounds
      (FixedPrime.Field.mk p w prime large fits) s (rounds failure)).clock path
  codeSize := FixedPrime.static_size_le
      (FixedPrime.Field.mk p w prime large fits) s (rounds failure)

/-- One generated solver serves every admitted input record for the same public parameters. -/
@[entrypoint precision:=[failure]]
public theorem main (p w s : Nat) (failure : ℝ)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) (positive : 0 < failure) :
    ∃ candidate : Algorithm (.quantum AlgorithmGate.model .empty BitWord.model)
        (Execution.inputContext w s) (Execution.outputContext w s (rounds failure))
        (.option (.unsignedWord (s + 4))),
      candidate.Solves (problem p w s failure prime large fits) :=
  ⟨algorithm p w s failure prime large fits,
    complete_correct p w s failure prime large fits positive⟩

end

end QuantumAlg.EllipticCurve.LogicalResources
