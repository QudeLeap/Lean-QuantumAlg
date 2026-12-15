/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Size.Real
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Size.Real
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Four.Execution
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Four.Unmatched
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Shared.Four.Word
import all QuantumAlg.Components.Gates.Rotation.Multiplex.Four.Placement
import all QuantumAlg.Components.Gates.Hadamard.Three
import all QuantumAlg.Components.Oracle.UnitarySource.Conditional.Spectator
import Lean.Elab.Tactic.Omega

/-!
# Stored size of the actual shared four-branch QSVT execution

All coherent selectors, physical placements, restored work, constant phases,
the actual conditional inverse, and six boundary Hadamards remain counted.
-/

namespace QuantumAlg
noncomputable section

private lemma multiplexAt_size {width : Nat} (selector target : Fin width)
    (distinct : selector ≠ target) (oracles : OracleModel) (a b : ℝ) :
    (Gate.Rotation.Multiplex.circuitAt selector target distinct oracles a b).size = 8 := by
  rw [Gate.Rotation.Multiplex.circuitAt, UnitaryCircuit.unitaryCircuit_placeAt_size]
  rfl

private lemma fourRotation_size (oracles : OracleModel) (a b c d : ℝ) :
    (Gate.Rotation.Multiplex.Four.circuit oracles a b c d).size = 21 := by
  simp only [Gate.Rotation.Multiplex.Four.circuit, UnitaryCircuit.unitaryCircuit_seq_size,
    multiplexAt_size]
  rfl

private lemma fourPrefix_size (oracles : OracleModel) (width : Nat) (a b c d : ℝ) :
    (Gate.Rotation.Multiplex.Four.onPrefix oracles width a b c d).size = 22 := by
  rw [Gate.Rotation.Multiplex.Four.onPrefix, UnitaryCircuit.unitaryCircuit_placeAt_size,
    fourRotation_size]

private lemma threeHadamards_size (oracles : OracleModel) (width : Nat) :
    (Gate.Hadamard.three oracles width).size = 8 := by
  simp only [Gate.Hadamard.three, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
  rfl

namespace QSP.MultiQubit.QSVT

namespace SharedFour

/-- Native selector placement and both complete original flips contribute to the same tree. -/
lemma phase_size_le (m n : Nat) (positive : 0 < n) (oracles : OracleModel) (a b c d : ℝ) :
    (phase m n positive oracles a b c d).size ≤ 40 * m + 34 := by
  simp only [phase, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, fourPrefix_size]
  have bound := KnownZero.flip_size_le m n positive oracles
  omega

private lemma signal_size {m n : Nat} (controlled inverse : Bool) :
    (signal (m := m) (n := n) controlled inverse).size = 4 := by
  rw [signal, UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, Shared.signal,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, KnownZero.signal_size]

private lemma lastSignal_size_le {m n : Nat} (inverse : Bool) :
    (lastSignal (m := m) (n := n) inverse).size ≤ 10 := by
  rw [lastSignal, UnitaryCircuit.unitaryCircuit_onBinarySuffix_size,
    UnitarySource.Conditional.withSpectator, UnitaryCircuit.unitaryCircuit_placeAt_size]
  cases inverse with
  | false => change 3 ≤ 10; decide
  | true =>
      simp only [↓reduceIte, UnitarySource.Conditional.inverse,
        UnitaryCircuit.unitaryCircuit_seq_size, UnitarySource.Conditional.sourceInverse,
        UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
      change 10 ≤ 10
      exact le_rfl

private lemma selectedInitial_size (oracles : OracleModel) (width : Nat)
    (a b c d : ℝ) : (selectedInitial oracles width a b c d).size = 22 := by
  rw [selectedInitial, fourPrefix_size]

private lemma relative_size (oracles : OracleModel) (width : Nat) :
    (relative oracles width).size = 1 := rfl

private lemma wrap_size {oracles : OracleModel} {m n : Nat}
    (body : UnitaryCircuit AlgorithmGate.model oracles (layout m n)) :
    (wrap body).size = body.size + 18 := by
  rw [wrap, UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.unitaryCircuit_seq_size,
    threeHadamards_size]
  omega

end SharedFour

namespace ControlWork.Four

private lemma rotation_size (k n : Nat) (oracles : OracleModel) (a b c d : ℝ) :
    (rotation k n oracles a b c d).size = 22 := by
  rw [rotation, fourPrefix_size]

private lemma lastFlip_size (k n : Nat) (oracles : OracleModel) :
    (ControlWork.lastFlip k n oracles).size = 5 := rfl

private lemma firstRotation_size_le (k n : Nat) (oracles : OracleModel) (a b c d : ℝ) :
    (firstRotation k n oracles a b c d).size ≤ 40 * k + 57 := by
  simp only [firstRotation, lift, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, rotation_size]
  have bound := KnownZero.flip_size_le k (1 + n) (by omega) oracles
  omega

private lemma intersectionRotation_size_le (k n : Nat) (oracles : OracleModel)
    (a b c d : ℝ) : (intersectionRotation k n oracles a b c d).size ≤ 80 * k + 131 := by
  simp only [intersectionRotation, lift, UnitaryCircuit.unitaryCircuit_seq_size,
    UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, lastFlip_size]
  have first := firstRotation_size_le k n oracles (a / 2) (b / 2) (c / 2) (d / 2)
  have second := firstRotation_size_le k n oracles (-(a / 2)) (-(b / 2)) (-(c / 2)) (-(d / 2))
  omega

/-- All five original selector rotations and shared restored-work flips remain stored. -/
lemma phase_size_le (k n : Nat) (oracles : OracleModel) (a b c d : ℝ) :
    (phase k n oracles a b c d).size ≤ 80 * k + 154 := by
  rw [phase, UnitaryCircuit.unitaryCircuit_seq_size, rotation_size]
  have bound := intersectionRotation_size_le k n oracles (-4 * a) (-4 * b) (-4 * c) (-4 * d)
  omega

end ControlWork.Four

namespace KnownZero.Total.Four

/-- The original signal-work, control-work and empty-source choices share this size bound. -/
lemma phase_size_le (m n : Nat) (oracles : OracleModel) (a b c d : ℝ) :
    (phase m n oracles a b c d).size ≤ 80 * m + 74 := by
  cases n with
  | zero =>
      cases m with
      | zero =>
          change (Gate.Rotation.Multiplex.Four.onPrefix oracles 0 _ _ _ _).size ≤ 74
          rw [fourPrefix_size]
          decide
      | succ k =>
          change (ControlWork.Four.phase k 0 oracles a b c d).size ≤ 80 * (k + 1) + 74
          have bound := ControlWork.Four.phase_size_le k 0 oracles a b c d
          omega
  | succ n =>
      have actual : phase m (n + 1) oracles a b c d =
          SharedFour.phase m (n + 1) (Nat.zero_lt_succ n) oracles a b c d := by
        cases m <;> rfl
      rw [actual]
      have bound := SharedFour.phase_size_le m (n + 1) (Nat.zero_lt_succ n) oracles a b c d
      omega

/-- The common source schedule is stored once, together with each genuine selected phase. -/
lemma circuit_size_le {m n : Nat} (controlled : Bool)
    (phases : List ((ℝ × ℝ) × (ℝ × ℝ))) :
    (circuit (m := m) (n := n) controlled phases).size ≤
      1 + (80 * m + 80) * phases.length := by
  induction phases with
  | nil => change 1 ≤ 1; exact le_rfl
  | cons angles rest induction =>
      simp only [circuit, UnitaryCircuit.unitaryCircuit_seq_size, SharedFour.signal_size,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      have bound := phase_size_le m n (UnitarySource.model (m + n) controlled true false)
        angles.1.1 angles.1.2 angles.2.1 angles.2.2
      omega

private lemma unmatched_size_le {m n : Nat}
    (phases : List ((ℝ × ℝ) × (ℝ × ℝ))) (realAngle imaginaryAngle : ℝ) :
    (unmatched (m := m) (n := n) phases realAngle imaginaryAngle).size ≤
      7 + (80 * m + 80) * (phases.length + 1) := by
  simp only [unmatched, UnitaryCircuit.unitaryCircuit_seq_size, Nat.mul_add, Nat.mul_one]
  have body := circuit_size_le (m := m) (n := n) true phases
  have query := SharedFour.lastSignal_size_le (m := m) (n := n)
    (decide ((phases.length + 1) % 2 = 0))
  have phase := phase_size_le m n (UnitarySource.model (m + n) true true false)
    0 realAngle 0 imaginaryAngle
  omega

/-- The original word retains initialization, the unmatched query, relative phase
and both complete Hadamard boundaries. -/
lemma complexWord_size_le {m n : Nat} (phases : List ((ℝ × ℝ) × (ℝ × ℝ)))
    (realAngle imaginaryAngle realConstant imaginaryConstant : ℝ) :
    (complexWord (m := m) (n := n) phases realAngle imaginaryAngle
      realConstant imaginaryConstant).size ≤
      50 + (80 * m + 80) * (phases.length + 1) := by
  rw [complexWord, SharedFour.wrap_size]
  simp only [complexCore, UnitaryCircuit.unitaryCircuit_seq_size,
    SharedFour.selectedInitial_size, SharedFour.relative_size]
  have bound := unmatched_size_le (m := m) (n := n) phases realAngle imaginaryAngle
  omega

end KnownZero.Total.Four
end QSP.MultiQubit.QSVT
end
end QuantumAlg
