/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.Group
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Problem
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput
import all QuantumAlg.Core.Algorithm.Problem

/-! # The accepted point equation and the unique bounded subgroup scalar -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Measured

open FiniteCyclicDLP FiniteCyclicDLP.Canonical.Probability

variable {p : Nat} {E : PrimeFieldShortWeierstrass p}

/-- The classical point checker uses exactly the original known-order group target. -/
lemma groupScalar_eq_target_iff [Fact p.Prime]
    (problem : KnownOrderProblem E.GroupPoint) (scalar : Nat) :
    scalar • problem.generator.toMathlib = problem.target.toMathlib ↔
      problem.generator ^ scalar = problem.target := by
  rw [← Canonical.Recovery.AttemptSoundness.groupPoint_pow_toMathlib
    E problem.generator scalar]
  constructor
  · intro equality
    apply (groupPointEquiv E).injective
    exact equality
  · intro equality
    exact congrArg GroupPoint.toMathlib equality

/-- A proof-side secret witness satisfies the same classical point check. -/
lemma secret_groupScalar_eq_target [Fact p.Prime]
    (problem : KnownOrderProblem E.GroupPoint)
    (input : FiniteCyclicDLP.Canonical.Probability.SecretInput problem) :
    input.secret.val • problem.generator.toMathlib = problem.target.toMathlib := by
  exact (groupScalar_eq_target_iff problem input.secret.val).mpr input.target_eq_generator_pow

variable [Fact p.Prime]

/-- Within the original subgroup order, the public point equation identifies the unique secret. -/
lemma bounded_groupScalar_eq_target_iff (problem : KnownOrderProblem E.GroupPoint)
    (input : SecretInput problem) (scalar : Nat) (bounded : scalar < problem.order) :
    scalar • problem.generator.toMathlib = problem.target.toMathlib ↔
      scalar = input.secret.val := by
  rw [groupScalar_eq_target_iff]
  constructor
  · intro accepted
    have sameResidue := pow_inj_mod.mp (accepted.trans input.target_eq_generator_pow.symm)
    let : NeZero problem.order := ⟨problem.order_ne_zero⟩
    have secretBound : input.secret.val < problem.order := ZMod.val_lt input.secret
    rw [← problem.order_eq_orderOf, Nat.mod_eq_of_lt bounded,
      Nat.mod_eq_of_lt secretBound] at sameResidue
    exact sameResidue
  · intro same
    rw [same]
    exact input.target_eq_generator_pow

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.ECDLP.Measured

namespace QuantumAlg.EllipticCurve.LogicalResources

noncomputable section

open Execution

/-- The independent success requirement uses the explicitly allowed failure probability. -/
def successLowerBound (failure : ℝ) : ProbabilityLowerBound where
  value := 1 - ENNReal.ofReal failure
  le_one := tsub_le_self

end

end QuantumAlg.EllipticCurve.LogicalResources
