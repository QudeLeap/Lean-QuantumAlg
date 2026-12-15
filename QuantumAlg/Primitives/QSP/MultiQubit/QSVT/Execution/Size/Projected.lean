/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Native.Balanced
public import QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Shared.Constant
public import QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Native.Balanced
import all QuantumAlg.Primitives.QSP.MultiQubit.QSVT.Shared.Constant
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Components.Gates.Construction
import Lean.Elab.Tactic.Omega

/-!
# Stored size of the actual projected QSVT words

Source placement, both projector calls, rotation and sequential nodes are
counted directly. Moving the odd-degree boundary projector retains the total
size. The constant-degree implementation remains its original single leaf.
-/

namespace QuantumAlg
noncomputable section

private lemma projectedSource_size (width : Nat) (controlled inverse : Bool) :
    (ProjectedSignal.Source.circuit AlgorithmGate.model width controlled inverse).size = 1 := by
  cases inverse <;> rfl

private lemma projectedFlip_size (width : Nat) (controlled right : Bool) :
    (ProjectedSignal.Circuit.projectorFlip AlgorithmGate.model width controlled right).size =
      1 := by
  cases right <;> rfl

namespace QSP.MultiQubit.QSVT

/-- Both copies of the flip, the native rotation and both sequence nodes remain stored. -/
lemma ProjectorPhase.circuit_size {oracles : OracleModel} {width : Nat}
    (flip : UnitaryCircuit AlgorithmGate.model oracles (ProjectorPhase.layout width)) (angle : ℝ) :
    (ProjectorPhase.circuit flip angle).size = 3 + 2 * flip.size := by
  change 1 + (1 + flip.size + 1) + flip.size = 3 + 2 * flip.size
  omega

namespace Native

/-- The actual suffix embedding adds one node around its source-query leaf. -/
lemma signal_size {width : Nat} (controlled inverse : Bool) :
    (signal (width := width) controlled inverse).size = 2 := by
  rw [signal, UnitaryCircuit.unitaryCircuit_onBinarySuffix_size, projectedSource_size]

/-- A projected phase stores its two projector leaves, rotation and two sequence nodes. -/
lemma phase_size {width : Nat} (controlled right : Bool) (angle : ℝ) :
    (phase (width := width) controlled right angle).size = 5 := by
  rw [phase, ProjectorPhase.circuit_size, projectedFlip_size]

/-- The complete actual alternating word includes its initial identity at every degree. -/
lemma circuit_size {width : Nat} (controlled : Bool) (phases : List ℝ) :
    (circuit (width := width) controlled phases).size = 1 + 9 * phases.length := by
  induction phases with
  | nil => rfl
  | cons angle rest induction =>
      simp only [circuit, UnitaryCircuit.unitaryCircuit_seq_size, induction,
        signal_size, phase_size, List.length_cons]
      omega

namespace Balanced

private lemma projectorFlip_size {width : Nat} (controlled right : Bool) :
    (projectorFlip (width := width) controlled right).size = 1 :=
  QuantumAlg.projectedFlip_size width controlled right

private lemma rotation_size {width : Nat} (controlled : Bool) (angle : ℝ) :
    (rotation (width := width) controlled angle).size = 1 := rfl

/-- The unchanged odd-boundary construction stores exactly the same total node count. -/
lemma oddCircuit_size {width : Nat} (controlled : Bool) (angle : ℝ) (tail : List ℝ) :
    (oddCircuit (width := width) controlled angle tail).size = 1 + 9 * (tail.length + 1) := by
  simp only [oddCircuit, oddCore, phasePrefix, UnitaryCircuit.unitaryCircuit_seq_size,
    projectorFlip_size, rotation_size, Native.circuit_size, Native.signal_size]
  omega

end Balanced
end Native

/-- The real scalar boundary uses its actual single native rotation even with an empty suffix. -/
lemma Shared.constantInitial_size (oracles : OracleModel) (width : Nat) (constant : ℝ) :
    (Shared.constantInitial oracles width constant).size = 1 := rfl

end QSP.MultiQubit.QSVT
end
end QuantumAlg
