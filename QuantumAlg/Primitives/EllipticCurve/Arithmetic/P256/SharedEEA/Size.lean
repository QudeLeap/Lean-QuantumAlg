/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Arithmetic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Boundary.Program
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Selection.Quotient
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Arithmetic
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.SharedEEA.Size.Lists
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Size.Selection

/-! # A literal syntax allowance for the fixed original P-256 inversion word -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

private abbrev p256 := EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.modulus

/-- The two actual fixed arithmetic children each lie within an independent syntax allowance. -/
lemma p256_arithmetic_size_le (coefficient : Bool) :
    (arithmeticProgram 256 (by decide) coefficient).size ≤
      if coefficient then 750000 else 1700000 := by
  have bound := arithmetic_size 256 (by decide) coefficient
  unfold SizeBound at bound
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card] at bound
  have single := p256_arithmeticProgram_singleQubit_direct coefficient
  have cnot := p256_arithmeticProgram_cnot_direct coefficient
  have toffoli := p256_arithmeticProgram_toffoli_direct coefficient
  have width : (256 : Nat).size = 9 := by decide
  rw [width] at bound
  cases coefficient <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega

/-- The fixed P-256 boundary counts both actual predicates and all four full length writes. -/
lemma p256_boundary_size_le : (ControlledBoundary.program 256 (by decide)).size ≤ 1000000 := by
  have bound := boundary_size 256 (by decide)
  unfold SizeBound at bound
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card] at bound
  have single := ControlledBoundary.p256_program_singleQubit_count
  have cnot := ControlledBoundary.p256_program_cnot_count_le
  have toffoli := ControlledBoundary.p256_program_toffoli_count_le
  omega

/-- The actual sign and quotient selection stores both branches of the complete pruned trie. -/
lemma p256_sign_quotient_size_le : (ControlledSignQuotient.program 256).size ≤ 13107 := by
  have bounded := sign_quotient 256
  unfold SizeBound at bounded
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card,
    ControlledSignQuotient.p256_program_singleQubit_count,
    ControlledSignQuotient.p256_program_cnot_count,
    ControlledSignQuotient.p256_program_toffoli_count] at bounded
  exact bounded

private lemma body_bound (width : Nat) (enough : 2 ≤ width.size) (same : width = 256) :
    (bodyProgram width enough).size ≤ 2477717 := by
  subst width
  have leftShift := p256_shift_size false
  have rightShift := p256_shift_size true
  have remainder := p256_arithmetic_size_le false
  have coefficient := p256_arithmetic_size_le true
  have zeroPhase := p256_phase_update_size false
  have onePhase := p256_phase_update_size true
  have selection := p256_sign_quotient_size_le
  rw [bodyProgram_size]
  simp only [Bool.false_eq_true, ite_false, ite_true] at *
  omega

private lemma boundary_bound (width : Nat) (enough : 2 ≤ width.size) (same : width = 256) :
    (ControlledBoundary.program width enough).size ≤ 1000000 := by
  subst width
  exact p256_boundary_size_le

/-- The stored EEA includes one cycle, its four native bodies and both original ports. -/
lemma p256_program_size_le (nontrivial : 1 < p256) :
    (program p256 nontrivial).size ≤ 35586669 := by
  let enough := PredicateLayout.modulus_length_width p256 nontrivial
  have body := body_bound p256.size enough ControlledCounts.p256_size
  have boundary := boundary_bound p256.size enough ControlledCounts.p256_size
  have loadSize : (ControlledInitialization.loadProgram p256).size = 255 := p256_load_size
  have initialSize : (ControlledInitialization.program p256).size = 10482199 :=
    p256_initialization_size
  have completeSize : (ControlledCompletion.program p256).size = 14192303 := p256_completion_size
  have unloadSize : (ControlledCompletion.unloadProgram p256).size = 1035 := p256_unload_size
  rw [program_size]
  change 9 + (ControlledInitialization.loadProgram p256).size +
    (ControlledInitialization.program p256).size + 4 * (bodyProgram p256.size enough).size +
      (ControlledBoundary.program p256.size enough).size +
        (ControlledCompletion.program p256).size +
          (ControlledCompletion.unloadProgram p256).size ≤ _
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
