/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Size.Projected
public import QuantumAlg.Components.Gates.Toffoli.Refinement.Size
public import QuantumAlg.Core.Base.UnitaryCircuit.Size.Binary
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Execution.Size.Projected
import all QuantumAlg.Components.Gates.Toffoli.Refinement.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Binary
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Block
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.Total.Phase
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.KnownZero.ControlWork
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Scalar
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Pattern
import Lean.Elab.Tactic.Omega

/-!
# Stored-size bounds for the actual known-projector Hermitian word

The masked native list retains both masks and its final identity. Both restored
work choices, empty source width, boundary Hadamards and the actual Toffoli
replacement remain in the counted construction.
-/

namespace QuantumAlg.QSP.MultiQubit.QSVT
noncomputable section

/-- The actual scalar dilation is one stored native leaf on every source width. -/
lemma Scalar.circuit_size (oracles : OracleModel) (m n : Nat) (value : ℂ)
    (bounded : Complex.normSq value ≤ 1) :
    (Scalar.circuit oracles m n value bounded).size = 1 := rfl

/-- The stored controlled-rotation tree includes both copies of its actual flip. -/
lemma ProjectorPhase.controlledRotation_size {oracles : OracleModel} {width : Nat}
    (flip : UnitaryCircuit AlgorithmGate.model oracles (ProjectorPhase.layout width)) (angle : ℝ) :
    (ProjectorPhase.controlledRotation flip angle).size = 5 + 2 * flip.size := by
  change 1 + 1 + (ProjectorPhase.circuit flip (-(angle / 2))).size = _
  rw [ProjectorPhase.circuit_size]
  omega

namespace KnownZero

/-- The concrete restored-work flip is bounded by its actual masked list length. -/
lemma flip_size_le (m n : Nat) (positive : 0 < n) (oracles : OracleModel) :
    (flip m n positive oracles).size ≤ 20 * m + 3 := by
  have length := (ZeroProjector.SourceWork.layout m n positive).patternGates_length_le
    (fun _ => false)
  have actual : (flip m n positive oracles).size =
      2 * ((ZeroProjector.SourceWork.layout m n positive).patternGates
        (fun _ => false)).length + 1 :=
    EncodedBit.GateSpec.gateSpec_programList_size
      (encoding := ZeroProjector.SourceWork.encoding m n) (physical m n) oracles
      ((ZeroProjector.SourceWork.layout m n positive).patternGates (fun _ => false))
  omega

/-- Both complete restored-work flips and the native phase rotation remain stored. -/
lemma phase_size_le (m n : Nat) (positive : 0 < n) (oracles : OracleModel) (angle : ℝ) :
    (phase m n positive oracles angle).size ≤ 40 * m + 9 := by
  rw [phase, ProjectorPhase.circuit_size]
  have bound := flip_size_le m n positive oracles
  omega

/-- A source query keeps its actual suffix embedding. -/
lemma signal_size {m n : Nat} (controlled inverse : Bool) :
    (signal (m := m) (n := n) controlled inverse).size = 2 := by
  rw [signal, UnitaryCircuit.unitaryCircuit_onBinarySuffix_size]
  cases inverse <;> rfl

end KnownZero

namespace ControlWork

private lemma lastFlip_size (k n : Nat) (oracles : OracleModel) :
    (lastFlip k n oracles).size = 5 := rfl

private lemma firstRotation_size_le (k n : Nat) (oracles : OracleModel) (angle : ℝ) :
    (firstRotation k n oracles angle).size ≤ 40 * k + 11 := by
  rw [firstRotation, ProjectorPhase.controlledRotation_size]
  have bound := KnownZero.flip_size_le k (1 + n) (by omega) oracles
  omega

/-- The existing control-work path includes both half rotations and both final-control flips. -/
lemma phase_size_le (k n : Nat) (oracles : OracleModel) (angle : ℝ) :
    (phase k n oracles angle).size ≤ 80 * k + 37 := by
  change 1 + 1 + (intersectionRotation k n oracles (-4 * angle)).size ≤ _
  simp only [intersectionRotation, UnitaryCircuit.unitaryCircuit_seq_size, lastFlip_size]
  have first := firstRotation_size_le k n oracles ((-4 * angle) / 2)
  have second := firstRotation_size_le k n oracles (-((-4 * angle) / 2))
  omega

end ControlWork

namespace KnownZero.Total

/-- One structural bound covers all three original source-width branches. -/
lemma phase_size_le (m n : Nat) (oracles : OracleModel) (angle : ℝ) :
    (phase m n oracles angle).size ≤ 80 * m + 9 := by
  cases n with
  | zero =>
      cases m with
      | zero => change 1 ≤ 9; decide
      | succ k =>
          change (ControlWork.phase k 0 oracles angle).size ≤ 80 * (k + 1) + 9
          have bound := ControlWork.phase_size_le k 0 oracles angle
          omega
  | succ n =>
      rw [totalPhase_of_positive m (n + 1) (Nat.zero_lt_succ n)]
      have bound := KnownZero.phase_size_le m (n + 1) (Nat.zero_lt_succ n) oracles angle
      omega

/-- Every stored source slot includes its phase tree, source placement and sequence nodes. -/
lemma circuit_size_le {m n : Nat} (controlled : Bool) (phases : List ℝ) :
    (circuit (m := m) (n := n) controlled phases).size ≤
      1 + (80 * m + 13) * phases.length := by
  induction phases with
  | nil => change 1 ≤ 1; exact le_rfl
  | cons angle phases induction =>
      simp only [circuit, UnitaryCircuit.unitaryCircuit_seq_size, KnownZero.signal_size,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      have bound := phase_size_le m n (UnitarySource.model (m + n) controlled true false) angle
      omega

/-- Both original boundary Hadamards and both sequence nodes contribute. -/
lemma zeroBlockCircuit_size_le {m n : Nat} (controlled : Bool) (phases : List ℝ) :
    (zeroBlockCircuit (m := m) (n := n) controlled phases).size ≤
      5 + (80 * m + 13) * phases.length := by
  change 1 + (1 + 1 + (circuit (m := m) (n := n) controlled phases).size) + 1 ≤ _
  have bound := circuit_size_le (m := m) (n := n) controlled phases
  omega

/-- Count the unchanged native expansion after its real Toffoli substitutions. -/
lemma expandedZeroBlockCircuit_size_le {m n : Nat} (controlled : Bool) (phases : List ℝ) :
    (Gate.Toffoli.expand (zeroBlockCircuit (m := m) (n := n) controlled phases)).size ≤
      30 * (5 + (80 * m + 13) * phases.length) :=
  (Gate.Toffoli.toffoliExpansion_size_le _).trans
    (Nat.mul_le_mul_left 30 (zeroBlockCircuit_size_le controlled phases))

end KnownZero.Total
end
end QuantumAlg.QSP.MultiQubit.QSVT
