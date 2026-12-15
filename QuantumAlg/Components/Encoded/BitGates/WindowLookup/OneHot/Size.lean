/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.OneHot.Restoration
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Layer.Native
import Lean.Elab.Tactic.Omega

/-! # Independent static size of the actual native unary preparation and adjoint -/

namespace QuantumAlg.EncodedBit.WindowLookup

noncomputable section

private lemma nativeLayer_size {gates : GateModel} {oracles : OracleModel} {count : Nat}
    {layout : QuantumLayout count} (applications : List (GateModel.Application gates layout))
    (separate : applications.Pairwise (fun first last =>
      Disjoint first.embedding.selection last.embedding.selection)) :
    (UnitaryCircuit.nativeLayer (oracles := oracles) applications separate).size =
      2 * applications.length + 2 := by
  induction applications with
  | nil => rfl
  | cons head rest ih =>
      let tail := (UnitaryCircuit.buildNativeLayer (oracles := oracles)
        rest (List.pairwise_cons.mp separate).2).val
      have tailSize := ih (List.pairwise_cons.mp separate).2
      change 1 + tail.body.size = 2 * rest.length + 2 at tailSize
      change 1 + (1 + 1 + tail.body.size) = 2 * (rest.length + 1) + 2
      omega

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

private lemma move_size {count : Nat} (frame : UnaryMoveFrame encoding count)
    (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (frame.program physical oracles).size = 4 * count + 4 := by
  unfold UnaryMoveFrame.program UnaryMoveFrame.copyProgram Word.controlledXorIntoProgram
  rw [UnitaryCircuit.unitaryCircuit_seq_size, GateSpec.gateSpec_programList_size,
    Word.controlledXorIntoGates_length]
  unfold CnotLayer.program GateSpec.parallelProgramList CnotLayer.gates UnaryMoveFrame.cleanupLayer
  rw [nativeLayer_size, List.length_map, List.length_map, List.length_ofFn]
  omega

namespace UnaryFrame

private lemma stages_size {width : Nat} (frame : UnaryFrame encoding width)
    (physical : QubitLayout encoding.width) (oracles : OracleModel)
    (remaining depth : Nat) (fits : depth + remaining = width) :
    (frame.stagesProgramAt physical oracles remaining depth fits).size =
      4 * (2 ^ width - 2 ^ depth) + 5 * remaining + 1 := by
  induction remaining generalizing depth with
  | zero =>
      have same : depth = width := by omega
      subst depth
      simp only [stagesProgramAt, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      rfl
  | succ remaining ih =>
      rw [stagesProgramAt, UnitaryCircuit.unitaryCircuit_seq_size, move_size, ih]
      have deeper : depth + 1 ≤ width := by omega
      have power : 2 ^ (depth + 1) ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) deeper
      rw [pow_succ] at power ⊢
      omega

/-- The actual unary size counts its seed and every existing geometric move layer. -/
lemma program_size {width : Nat} (frame : UnaryFrame encoding width)
    (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (frame.program physical oracles).size = 4 * (2 ^ width - 1) + 5 * width + 3 := by
  rw [program, UnitaryCircuit.unitaryCircuit_seq_size, stages_size, pow_zero]
  change 1 + 1 + (4 * (2 ^ width - 1) + 5 * width + 1) = _
  omega

/-- The original actual adjoint contributes its full generated reversal nodes. -/
lemma uncomputeProgram_size_le {width : Nat} (frame : UnaryFrame encoding width)
    (physical : QubitLayout encoding.width) :
    (frame.uncomputeProgram physical).size ≤ 2 * (4 * (2 ^ width - 1) + 5 * width + 3) := by
  unfold uncomputeProgram
  have exactBound := AlgorithmGate.oracleFreeAdjoints_size_le .empty (frame.program physical .empty)
  rw [program_size] at exactBound
  exact (Nat.le_add_right _ 1).trans exactBound

end UnaryFrame

end

end QuantumAlg.EncodedBit.WindowLookup
