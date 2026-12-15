/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Components.Oracle.ZeroReflection.Workspace
import all QuantumAlg.Components.Oracle.ZeroReflection.Small.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.Small.PhaseProgram
import all QuantumAlg.Components.Oracle.ZeroReflection.OneDirty.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.OneDirty.Coordinates
import all QuantumAlg.Components.Oracle.ZeroReflection.Phase.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.Phase.Coordinates
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.ControlledZeroReflection
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.ZeroReflection
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Phase
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.MultiControl
import all QuantumAlg.Components.Encoded.BitGates.Word.Complement
import all QuantumAlg.Components.Encoded.BitGates.Hadamard.Conjugation
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Stored syntax of the actual elementary zero reflections -/

namespace QuantumAlg.ZeroReflection

open EncodedBit
open UnitaryCircuit

noncomputable section

/-- One source-width allowance covers both literal reflection forms and physical placement. -/
@[expose] public def reflectionCodeSize (width : Nat) : Nat := 20 * width + 21

private lemma phaseProgram_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {controls : Nat} (layout : Word.OneDirtyLayout (encoding := encoding) controls)
    (physical : QubitLayout encoding.width) (oracles : OracleModel) :
    (layout.phaseProgram physical oracles).size = 2 * layout.gates.length + 5 := by
  rw [Word.OneDirtyLayout.phaseProgram, conjugateHadamard, unitaryCircuit_seq_size,
    unitaryCircuit_seq_size, GateSpec.gateSpec_programList_size]
  have leaf : (layout.output.hadamard physical oracles).size = 1 := rfl
  omega

private lemma small_size {oracles : OracleModel} (width : Nat)
    (physical : QubitLayout width) (small : width ≤ 3) :
    (Small.program oracles width physical small).size + 1 ≤ reflectionCodeSize width := by
  interval_cases width
  · exact show 2 ≤ 21 by decide
  · exact show 2 ≤ 41 by decide
  · exact show 10 ≤ 61 by decide
  · exact show 24 ≤ 81 by decide

lemma smallPhase_size_le (oracles : OracleModel) (phases width : Nat)
    (physical : QubitLayout (phases + width)) (small : width ≤ 2) (control : Fin phases) :
    (SmallPhase.program oracles phases width physical small control).size ≤
      reflectionCodeSize width := by
  interval_cases width
  · exact show 1 ≤ 21 by decide
  · exact show 5 ≤ 41 by decide
  · exact show 19 ≤ 61 by decide

private lemma oneDirty_size_le (oracles : OracleModel) (controls : Nat)
    (physical : QubitLayout (controls + 1 + 1)) :
    (OneDirty.program oracles controls physical).size ≤ reflectionCodeSize (controls + 1) := by
  let layout := OneDirty.layout controls
  let placed : QubitLayout (OneDirty.encoding controls).width := physical
  have leaf : (layout.output.globalMinus placed oracles).size = 1 := rfl
  have gates := layout.gates_length_le
  change 1 + (1 + (1 + (GateSpec.programList placed oracles
      layout.reflectionWord.complementGates).size + (layout.phaseProgram placed oracles).size) +
    (GateSpec.programList placed oracles layout.reflectionWord.complementGates.reverse).size) +
      (layout.output.globalMinus placed oracles).size ≤ _
  rw [GateSpec.gateSpec_programList_size, GateSpec.gateSpec_programList_size,
    phaseProgram_size, List.length_reverse,
    Word.complementGates_length, reflectionCodeSize, leaf]
  omega

lemma phaseWorkspace_size_le (oracles : OracleModel) (phases controls : Nat)
    (physical : QubitLayout (phases + (controls + 1))) (control work : Fin phases)
    (different : control ≠ work) :
    (PhaseWorkspace.program oracles phases controls physical control work different).size ≤
      reflectionCodeSize (controls + 1) := by
  let layout := PhaseWorkspace.layout phases controls work
  let placed : QubitLayout (PhaseWorkspace.encoding phases controls).width := physical
  let head := PhaseWorkspace.phaseBit phases controls control
  let controlled := layout.withControl head
    (PhaseWorkspace.control_source_ne phases controls control work)
    (PhaseWorkspace.control_output_ne phases controls control work)
    (PhaseWorkspace.control_work_ne phases controls control work different)
  have leaf : (head.pauliZ placed oracles).size = 1 := rfl
  have gates := controlled.gates_length_le
  change 1 + (1 + (1 + (GateSpec.programList placed oracles
      layout.reflectionWord.complementGates).size +
      (controlled.phaseProgram placed oracles).size) +
    (GateSpec.programList placed oracles layout.reflectionWord.complementGates.reverse).size) +
      (head.pauliZ placed oracles).size ≤ _
  rw [GateSpec.gateSpec_programList_size, GateSpec.gateSpec_programList_size, phaseProgram_size,
    List.length_reverse, Word.complementGates_length, reflectionCodeSize, leaf]
  omega

private lemma workspaceCast_size (oracles : OracleModel) {left right : Nat} (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (Workspace.physical left).toQuantum) :
    (Workspace.castCircuit oracles same body).size = body.size := by
  cases same
  rfl

lemma workspace_size_le (oracles : OracleModel) (width count : Nat) (nonzero : count ≠ 0) :
    (Workspace.reflection oracles width count nonzero).size ≤ reflectionCodeSize width := by
  cases width with
  | zero =>
      rw [Workspace.reflection, unitaryCircuit_onBinaryPrefix_size]
      have small := small_size (oracles := oracles) 0 (Workspace.physical 0) (by omega)
      omega
  | succ width =>
      by_cases small : width + 1 ≤ 3
      · rw [Workspace.reflection, dite_eq_left small, unitaryCircuit_onBinaryPrefix_size]
        have size := small_size (oracles := oracles) (width + 1)
          (Workspace.physical (width + 1)) small
        omega
      · rw [Workspace.reflection, dite_eq_right small, workspaceCast_size]
        exact oneDirty_size_le oracles width (Workspace.physical (width + 1 + 1))

end

end QuantumAlg.ZeroReflection
