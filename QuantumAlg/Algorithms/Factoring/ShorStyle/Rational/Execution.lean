/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.ShorStyle.Real.Execution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Run.State
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.BorrowedGuarantees
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.CapacitySpace
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.ScalarLedger
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Uniform.Size

/-! # Execution support for the positive-count stored-modulus Shor run -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Execution Canonical Canonical.DeclaredSource.Runtime
open RealTarget (executionModel)

noncomputable section

/-- The source-calibrated rational schedule always stores at least one attempt. -/
@[expose] public def repetitionCount (width : Nat) (η : Real) : Nat :=
  max 1 ⌈Real.log η / Real.log (1 - 1 / (48 * (width : Real)) : Real)⌉₊

/-- Final storage of the positive-count run at the requested failure target. -/
public def post (width : Nat) (η : Real) : RuntimeCtx .quantum :=
  targetContext width η

/-- The declared interpretation and the borrowed modulus agree at the original capacity. -/
public def validInput {width : Nat}
    (environment : (executionModel width).Environment)
    (witness : RealTarget.CapacityInput.Witness width)
    (original : ExecutionState (Store (RealTarget.CapacityInput.pre width))
      (RealTarget.CapacityInput.pre width).register) :
    Prop :=
  width = modulusBits witness.modulus ∧ RealTarget.CapacityInput.valid environment witness original

/-- The original exact register width of a semiprime is at least two. -/
lemma legal_width {width : Nat} {witness : RealTarget.CapacityInput.Witness width}
    (originalWidth : width = modulusBits witness.modulus) : 2 ≤ width := by
  rw [originalWidth]
  change 1 < Nat.clog 2 witness.modulus
  exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 witness.factors.modulus_gt_two

/-- The well-formed original failure budget selects exactly its original retry count. -/
lemma repetitionCount_eq_original {N : Nat} (source : Canonical.Input N)
    (budget : FailureBudget) (admitted : budget.WellFormed) :
    repetitionCount (modulusBits N) budget.value = retryCount N budget :=
  borrowed_rational_count source budget admitted

/-- The borrowed entry leaves the complete final bank at zero with the incoming reference. -/
public def outputStateRequirement (width : Nat) (η : Real) :
    StateRequirement (RealTarget.CapacityInput.pre width) (post width η) :=
  targetStateRequirement width η

/-- Both parity arms read the same borrowed modulus and are built at public capacity. -/
public def algorithm (width : Nat) (positive : 0 < width) (η : Real) :
    Algorithm (executionModel width) (RealTarget.CapacityInput.pre width) (post width η)
      (.option (.unsignedWord width)) :=
  ⟨atTargetRun width positive η⟩

end
end QuantumAlg.Factoring.ShorStyle.Rational
