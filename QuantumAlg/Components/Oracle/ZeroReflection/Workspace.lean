/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Oracle.ZeroReflection.Small.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.OneDirty.Program
import all QuantumAlg.Components.Oracle.ZeroReflection.Resources
import all QuantumAlg.Components.Oracle.ZeroReflection
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix.Matrix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary
import all QuantumAlg.Core.Base.Layout.Qubit
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit
import all QuantumAlg.Core.Base.Tensor.Certified

import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.Encoded.BitGates.Word.Complement
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.ZeroReflection
import all QuantumAlg.Components.Encoded.BitGates.Word.OneDirty.Resources
/-!
# The minimal work suffix for a repeated elementary zero reflection

Small source widths and empty schedules need no work system. A nonempty
large-width schedule has exactly one arbitrary work system. The actual
physical placement preserves every source/work value and implements the
positive source reflection tensor identity, with its literal native ledger.
-/

namespace QuantumAlg.ZeroReflection.Workspace

noncomputable section

/-- One work wire is needed exactly for a nonempty large-width reflection schedule. -/
@[expose] public def helperWidth (n k : Nat) : Nat :=
  if k = 0 ∨ n ≤ 3 then 0 else 1

/-- The actual source register and its selected work suffix. -/
@[implicit_reducible, expose] public def totalQubits (n k : Nat) : Nat := n + helperWidth n k

lemma helperWidth_zero_iterations (n : Nat) : helperWidth n 0 = 0 := by
  simp [helperWidth]

lemma helperWidth_small (n k : Nat) (small : n ≤ 3) : helperWidth n k = 0 := by
  simp [helperWidth, small]

lemma helperWidth_large (n k : Nat) (nonzero : k ≠ 0) (large : ¬n ≤ 3) :
    helperWidth n k = 1 := by
  simp [helperWidth, nonzero, large]

private abbrev physical (width : Nat) : QubitLayout width where
  physical_idx := Fin.val
  physical_idx_injective := Fin.val_injective

private def castCircuit (oracles : OracleModel) {left right : Nat} (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (physical left).toQuantum) :
    UnitaryCircuit AlgorithmGate.model oracles (physical right).toQuantum := same ▸ body

private lemma castCircuit_matrix (oracles : OracleModel)
    {environment : oracles.Interpretation} {left right : Nat}
    (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (physical left).toQuantum) :
    ((castCircuit oracles same body).binaryMatrix environment) =
      UnitaryOperator.reindex (finCongr (congrArg (fun width => 2 ^ width) same))
        (body.binaryMatrix environment) := by
  cases same
  apply Subtype.ext
  rfl

private lemma castCircuit_eventCost (oracles : OracleModel) {left right : Nat}
    (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (physical left).toQuantum) :
    (castCircuit oracles same body).eventCost = body.eventCost := by
  cases same
  rfl

private lemma castCircuit_unitDepth (oracles : OracleModel) {left right : Nat}
    (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (physical left).toQuantum) :
    (castCircuit oracles same body).evaluatedEventDepth (fun _ => 1) =
      body.evaluatedEventDepth (fun _ => 1) := by
  cases same
  rfl

/-- Execute a source reflection with precisely the selected existing work suffix. -/
def reflection (oracles : OracleModel) : (n k : Nat) → k ≠ 0 →
    UnitaryCircuit AlgorithmGate.model oracles
      (QuantumSignature.qubits (totalQubits n k)).canonicalPlacement.layout
  | 0, k, _ => (Small.program oracles 0 (physical 0) (by omega)).onBinaryPrefix
      (helperWidth 0 k)
  | n + 1, k, nonzero =>
      if small : n + 1 ≤ 3 then
        (Small.program oracles (n + 1) (physical (n + 1)) small).onBinaryPrefix
          (helperWidth (n + 1) k)
      else
        castCircuit oracles
          (show n + 1 + 1 = totalQubits (n + 1) k by
            rw [totalQubits, helperWidth_large (n + 1) k nonzero small])
          (OneDirty.program oracles n (physical (n + 1 + 1)))

/-- Full matrix equality preserves the entire arbitrary work suffix and its correlations. -/
lemma reflection_matrix (oracles : OracleModel)
    {environment : oracles.Interpretation} (n k : Nat) (nonzero : k ≠ 0) :
    ((reflection oracles n k nonzero).binaryMatrix environment) =
      UnitaryOperator.tensor (zeroReflectionOperator n)
        (1 : UnitaryOperator (Qubits (helperWidth n k))) := by
  cases n with
  | zero =>
      rw [reflection, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_binaryMatrix]
      exact congrArg (fun operator => operator.tensor
        (1 : UnitaryOperator (Qubits (helperWidth 0 k))))
        (Small.program_matrix oracles (environment := environment) 0 (physical 0) (by omega))
  | succ n =>
      by_cases small : n + 1 ≤ 3
      · rw [reflection, dite_eq_left small,
          UnitaryCircuit.unitaryCircuit_onBinaryPrefix_binaryMatrix]
        exact congrArg (fun operator => operator.tensor
          (1 : UnitaryOperator (Qubits (helperWidth (n + 1) k))))
          (Small.program_matrix oracles
            (environment := environment) (n + 1) (physical (n + 1)) small)
      · rw [reflection, dite_eq_right small, castCircuit_matrix]
        have actual := OneDirty.program_matrix oracles
          (environment := environment) n (physical (n + 1 + 1))
        change (OneDirty.program oracles n (physical (n + 1 + 1))).binaryMatrix
          environment = _ at actual
        rw [actual]
        have transport (suffix : Nat) (same : 1 = suffix) :
            UnitaryOperator.reindex
              (finCongr (congrArg (fun width : Nat => 2 ^ width)
                (congrArg (fun extra => n + 1 + extra) same)))
              (UnitaryOperator.tensor (zeroReflectionOperator (n + 1))
                (1 : UnitaryOperator (Qubits 1))) =
              UnitaryOperator.tensor (zeroReflectionOperator (n + 1))
                (1 : UnitaryOperator (Qubits suffix)) := by
          cases same
          apply Subtype.ext
          rfl
        exact transport (helperWidth (n + 1) k)
          (helperWidth_large (n + 1) k nonzero small).symm

/-- Actual native multiplicities agree with the independently stated source-width budget. -/
lemma reflection_eventCost (oracles : OracleModel) (n k : Nat) (nonzero : k ≠ 0) :
    (reflection oracles n k nonzero).eventCost = elementaryEventPool oracles n := by
  cases n with
  | zero =>
      rw [reflection, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventCost]
      exact Small.program_eventCost oracles 0 (physical 0) (by omega)
  | succ n =>
      by_cases small : n + 1 ≤ 3
      · rw [reflection, dite_eq_left small, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventCost]
        exact Small.program_eventCost oracles (n + 1) (physical (n + 1)) small
      · rw [reflection, dite_eq_right small, castCircuit_eventCost]
        exact OneDirty.program_eventCost oracles n (physical (n + 1 + 1)) (by omega)

/-- The complete native sequence retains its independently bounded dependency depth. -/
lemma reflection_unitDepth (oracles : OracleModel) (n k : Nat) (nonzero : k ≠ 0) :
    (reflection oracles n k nonzero).evaluatedEventDepth (fun _ => 1) =
      elementaryGateCount n := by
  cases n with
  | zero =>
      rw [reflection, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_unit_depth]
      exact Small.program_unitDepth oracles 0 (physical 0) (by omega)
  | succ n =>
      by_cases small : n + 1 ≤ 3
      · rw [reflection, dite_eq_left small, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_unit_depth]
        exact Small.program_unitDepth oracles (n + 1) (physical (n + 1)) small
      · rw [reflection, dite_eq_right small, castCircuit_unitDepth]
        exact OneDirty.program_unitDepth oracles n (physical (n + 1 + 1)) (by omega)

section Size

open EncodedBit UnitaryCircuit

private lemma gateList_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    (layout : QubitLayout encoding.width) (oracles : OracleModel)
    (gates : List (GateSpec encoding)) :
    (GateSpec.programList layout oracles gates).size = 2 * gates.length + 1 := by
  induction gates with
  | nil => rfl
  | cons gate tail induction =>
      have leaf : (gate.program layout oracles).size = 1 := by cases gate <;> rfl
      rw [GateSpec.programList, unitaryCircuit_seq_size, leaf, induction, List.length_cons]
      omega

private lemma small_size (oracles : OracleModel) (width : Nat) (layout : QubitLayout width)
    (small : width ≤ 3) :
    (Small.program oracles width layout small).size + 1 ≤ 20 * width + 10 := by
  interval_cases width
  · change 2 ≤ 10
    decide
  · change 2 ≤ 30
    decide
  · change 10 ≤ 50
    decide
  · change 24 ≤ 70
    decide

private lemma dirty_gateCount_le (controls : Nat) (large : 3 ≤ controls) :
    Word.OneDirtyLayout.gateCount controls ≤ 8 * controls := by
  unfold Word.OneDirtyLayout.gateCount
  split_ifs <;> omega

private lemma dirty_size (oracles : OracleModel) (controls : Nat)
    (physical : QubitLayout (controls + 1 + 1)) (large : 3 ≤ controls) :
    (OneDirty.program oracles controls physical).size ≤ 20 * (controls + 1) + 10 := by
  let layout := OneDirty.layout controls
  have phase : (layout.phaseProgram physical oracles).size = 2 * layout.gates.length + 5 := by
    have hadamard : (layout.output.hadamard physical oracles).size = 1 := rfl
    have body := gateList_size physical oracles layout.gates
    change 1 + (1 + (layout.output.hadamard physical oracles).size +
      (GateSpec.programList physical oracles layout.gates).size) +
      (layout.output.hadamard physical oracles).size = _
    omega
  have globalMinus : (layout.output.globalMinus physical oracles).size = 1 := rfl
  have length : layout.gates.length = Word.OneDirtyLayout.gateCount controls :=
    layout.gates_length
  have count := dirty_gateCount_le controls large
  have forward := gateList_size physical oracles layout.reflectionWord.complementGates
  have backward := gateList_size physical oracles layout.reflectionWord.complementGates.reverse
  rw [List.length_reverse] at backward
  have complement := layout.reflectionWord.complementGates_length
  change 1 + (1 + (1 + (GateSpec.programList physical oracles
    layout.reflectionWord.complementGates).size + (layout.phaseProgram physical oracles).size) +
      (GateSpec.programList physical oracles layout.reflectionWord.complementGates.reverse).size) +
        (layout.output.globalMinus physical oracles).size ≤ _
  omega

private lemma cast_size (oracles : OracleModel) {left right : Nat} (same : left = right)
    (body : UnitaryCircuit AlgorithmGate.model oracles (physical left).toQuantum) :
    (castCircuit oracles same body).size = body.size := by
  cases same
  rfl

/-- Both exact reflection implementations fit one independent linear syntax bound. -/
lemma reflection_size_le (oracles : OracleModel) (n k : Nat) (nonzero : k ≠ 0) :
    (reflection oracles n k nonzero).size ≤ 20 * n + 10 := by
  cases n with
  | zero =>
      rw [reflection, unitaryCircuit_onBinaryPrefix_size]
      have bounded := small_size oracles 0 (physical 0) (by omega)
      omega
  | succ n =>
      by_cases small : n + 1 ≤ 3
      · rw [reflection, dite_eq_left small, unitaryCircuit_onBinaryPrefix_size]
        have bounded := small_size oracles (n + 1) (physical (n + 1)) small
        omega
      · rw [reflection, dite_eq_right small, cast_size]
        exact dirty_size oracles n (physical (n + 1 + 1)) (by omega)


end Size

end

end QuantumAlg.ZeroReflection.Workspace
