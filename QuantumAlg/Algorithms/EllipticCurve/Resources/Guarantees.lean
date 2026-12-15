/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
public import QuantumAlg.Algorithms.EllipticCurve.Resources.Bounds
public import QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Algorithms.EllipticCurve.Resources.Execution
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Caller
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Budget
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Calibration
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Success

import Mathlib.Tactic.NormNum

/-! # The verified distribution, joint restoration and stronger three-attempt guarantee -/

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open QuantumAlg.Execution PrimeFieldShortWeierstrass
open Arithmetic.Point.Window.Query.Sparse.Source (sparse_scoped_checked)

/-- The accepted scalar is checked against the original generator and target. -/
public def correct {p s : Nat} {E : PrimeFieldShortWeierstrass p} (I : ECDLPInstance E) :
    (CShape.option (.unsignedWord (s + 4))).Value → Prop
  | .optionNone => False
  | .optionSome word =>
    let _ : Fact p.Prime := ⟨E.prime⟩
    word.toNat < I.subgroupOrder ∧ word.toNat • I.basePoint.toMathlib = I.targetPoint.toMathlib

/-- The complete owned output bank must be zero on every observed outcome. -/
public def cleanBank (p w s : Nat) (count : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w) :
    StateRequirement (Execution.inputContext w s) (Execution.outputContext w s count) :=
  FixedPrime.zeroRequirement ⟨p, w, prime, large, fits⟩ s count

/-- No validity promise is needed for restoration. -/
public lemma restoration (p w s : Nat) (count : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {R : Register} (input : OracleInput .empty (Execution.inputContext w s) R) :
    let run := (algorithmAt p w s count prime large fits).run
    run.RestoresBorrowed environment input ∧
      (cleanBank p w s count prime large fits).Holds input.caller
        (run.finalState environment R input.state) :=
  ⟨FixedPrime.restores ⟨p, w, prime, large, fits⟩ s count environment input,
    FixedPrime.output_requirement ⟨p, w, prime, large, fits⟩ s count environment input⟩

/-- Exactly the two streams of full and partial sixteen-bit windows. -/
@[expose] public def windows (s : Nat) : Nat :=
  let k := (s + 4) / 16 + if (s + 4) % 16 = 0 then 0 else 1
  k + k

/-- Order margins for the stronger success bound. -/
@[expose] public def margins (r s : Nat) : Prop :=
  128 ≤ r ∧ 63 * 2 ^ s ≤ 64 * (r - 1) ∧ 2 * windows s * 262144 ≤ r - 1

variable (p w s : Nat)
    (prime : p.Prime) (large : 3 < p) (fits : p < 2 ^ w)
    (E : PrimeFieldShortWeierstrass p) (I : ECDLPInstance E)
    (order_le_capacity : I.subgroupOrder ≤ 2 ^ s)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment)
    {R : Register} (input : OracleInput .empty (Execution.inputContext w s) R)
    (valid : admittedInput p w s prime large fits E I order_le_capacity input.caller.localState)

include valid

/-- Every result is checked. The only possible failure is the empty result. -/
public lemma output_law (count : Nat) :
    let μ := (algorithmAt p w s count prime large fits).outputDistribution environment input
    (∀ word : (CShape.unsignedWord (s + 4)).Value, μ (.optionSome word) ≠ 0 →
      correct (s := s) I (.optionSome word)) ∧
    μ .optionNone ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ count) := by
  let F : FixedPrime.Field := ⟨p, w, prime, large, fits⟩
  let data := fittedInput fits E I order_le_capacity
  have measured := FixedPrime.measured_guarantee_of_law F s environment input data valid
    sparse_scoped_checked
  have law := FixedPrime.quarter_law F s environment input data valid measured count
  exact ⟨fun word live => law.1 (.optionSome word) live, law.2⟩

/-- The order decision selects the supported classical cost on valid inputs. -/
public def supportedLimit (w s order count : Nat) : Nat :=
  FixedPrime.supportedOperations w s order count

public lemma supported_work (count : Nat)
    (path : (algorithmAt p w s count prime large fits).run.code.Path)
    (live : (algorithmAt p w s count prime large fits).run.Supports
      environment R input.state path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        ((algorithmAt p w s count prime large fits).run.code.resourcePool path) ≤
      supportedLimit w s I.subgroupOrder count :=
  FixedPrime.supported_work ⟨p, w, prime, large, fits⟩ s count environment input
    (fittedInput fits E I order_le_capacity) valid path live

variable (strong : margins I.subgroupOrder s)

include strong

/-- The same measured program obtains the stronger result at every attempt count. -/
public lemma strong_success (count : Nat) :
    ENNReal.ofReal (1 - (1 / 5 : ℝ) ^ count) ≤
      ((algorithmAt p w s count prime large fits).relationalDistribution
        environment input).toOuterMeasure
        {pair | correct (s := s) I pair.2} := by
  rw [ENNReal.ofReal_sub _ (pow_nonneg (by norm_num) _), ENNReal.ofReal_one]
  exact FixedPrime.strong_success_of_law ⟨p, w, prime, large, fits⟩ s environment input
    (fittedInput fits E I order_le_capacity) valid sparse_scoped_checked
      ⟨strong.1, strong.2.1, strong.2.2⟩ count

/-- Three actual attempts suffice under the order margins. -/
public lemma three_attempts :
    ENNReal.ofReal (124 / 125 : ℝ) ≤
      ((algorithmAt p w s 3 prime large fits).relationalDistribution
        environment input).toOuterMeasure
        {pair | correct (s := s) I pair.2} := by
  rw [show (124 / 125 : ℝ) = 1 - (1 / 5) ^ 3 by norm_num]
  exact strong_success p w s prime large fits E I order_le_capacity environment input valid strong 3

end

end QuantumAlg.EllipticCurve.LogicalResources
