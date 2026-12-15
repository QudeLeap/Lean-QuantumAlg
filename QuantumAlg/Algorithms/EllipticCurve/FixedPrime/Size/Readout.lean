/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Circuit.Switch.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Record.Lift
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Size.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule

/-! # Static window readout includes identities, all prior slots, and both correction arms -/

namespace QuantumAlg.QuantumFourierTransform.Semiclassical.Window

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {total active : Nat}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}

private lemma phase_prefix_static_size (inverse : Bool)
    (wires : Fin active ↪ Fin ctx.systemCount)
    (qubits : ∀ index, (ctx.quantumLayout.wire (wires index)).dimension = 2)
    (count : Nat) (bounded : count ≤ active) :
    (phasePrefix inverse wires qubits count bounded).size = 1 + 2 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [phasePrefix, UnitaryCircuit.unitaryCircuit_seq_size, ih]
    change 1 + (1 + 2 * count) + 1 = 1 + 2 * (count + 1)
    omega

private lemma head_phase_static_le (ports : Ports ctx total (active + 1))
    (value : CShape.Value (.finite (ctx.quantumLayout.wire (ports.wires 0)).dimension)) :
    (afterHead ports value).size ≤ 3 + 2 * active := by
  have phase :
    (selectedPhase true ports.tail.wires ports.tail.qubits value).size ≤ 1 + 2 * active := by
    cases value with
    | finite bit =>
      change (if bit.val = 1 then phaseLayer true ports.tail.wires ports.tail.qubits
        else UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout).size ≤ _
      split_ifs
      · exact (phase_prefix_static_size true ports.tail.wires ports.tail.qubits active le_rfl).le
      · rw [UnitaryCircuit.unitaryCircuit_identity_size]
        omega
  have shift :
      (QuditShift.qubitShiftCircuit ctx.quantumLayout (ports.wires 0) (ports.qubits 0)
        .empty (-value.toFin)).size = 1 := by
    unfold QuditShift.qubitShiftCircuit
    split <;> rfl
  unfold afterHead
  rw [UnitaryCircuit.unitaryCircuit_seq_size, shift]
  omega

private lemma readout_stage_size_le (ports : Ports ctx total (active + 1)) :
    (stage (operations := operations) (services := services) ports).size ≤ 14 + 4 * active := by
  let destination := ports.measuredOutput 0
  let arms : Fin (ctx.quantumLayout.wire (ports.wires 0)).dimension →
      Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx false :=
    fun value => .unitary (afterHead ports (.finite value))
  have selected := Circuit.switch_size_le (.storage destination.toCStorageRef) arms
    (4 + 2 * active) (by
      intro amount
      have size := head_phase_static_le ports (.finite amount)
      change 1 + (afterHead ports (.finite amount)).size ≤ _
      omega)
  have limit :
    (Circuit.switch (.storage destination.toCStorageRef) arms).size ≤ 9 + 4 * active := by
    have binary := ports.qubits 0
    have counted :
        ((ctx.quantumLayout.wire (ports.wires 0)).dimension : Nat) - 1 +
          ((ctx.quantumLayout.wire (ports.wires 0)).dimension : Nat) * (4 + 2 * active) =
            9 + 4 * active := by
      rw [binary]
      change 1 + 2 * (4 + 2 * active) = 9 + 4 * active
      omega
    exact selected.trans_eq counted
  change 1 + 2 + (1 + 1 + (Circuit.switch (.storage destination.toCStorageRef) arms).size) ≤ _
  omega

private lemma readout_static_size_le (count maximum : Nat) (bounded : count ≤ maximum)
    (ports : Ports ctx total count) :
    (readout (operations := operations) (services := services) count ports).size ≤
      1 + count * (15 + 4 * maximum) := by
  induction count with
  | zero => simp only [readout, Circuit.circuit_id_size, Nat.zero_mul, Nat.add_zero, le_rfl]
  | succ count ih =>
    have head := readout_stage_size_le (operations := operations) (services := services) ports
    have tail := ih (Nat.le_of_succ_le bounded) ports.tail
    rw [readout, Circuit.circuit_seq_size, Nat.succ_mul]
    omega

private lemma fixed_feedback_phase_size (ports : Ports ctx total active)
    (current : Fin active) (previous : BitPosition total) (outcome : CShape.Value (.finite 2)) :
    (Feedback.phaseProgram (oracles := .empty) ports previous current outcome).size = 1 := by
  cases outcome with
  | finite bit =>
    change (if bit.val = 1 then Gate.singleQubitAt ctx.quantumLayout .empty
        (phaseGateOp (-Source.phaseAngle ((ports.position current).val - previous.2.val - 1)))
        (ports.wires current) (ports.qubits current)
      else UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout).size = 1
    split_ifs <;> rfl

private lemma one_feedback_static_size_le (ports : Ports ctx total active)
    (current : Fin active) (previous : BitPosition total) :
    (Feedback.one (oracles := .empty) (operations := operations) (services := services)
      ports previous current).size ≤ 5 := by
  unfold Feedback.one
  split
  · change 1 + (1 + (Feedback.phaseProgram (oracles := .empty)
      ports previous current (.finite 1)).size) + (1 + (Feedback.phaseProgram (oracles := .empty)
      ports previous current (.finite 0)).size) ≤ 5
    rw [fixed_feedback_phase_size, fixed_feedback_phase_size]
  · rw [Circuit.circuit_id_size]
    decide

private lemma feedback_at_static_size_le (ports : Ports ctx total active) (current : Fin active)
    (past : List (BitPosition total)) :
    (feedbackAt (operations := operations) (services := services) ports current past).size ≤
      1 + 6 * past.length := by
  induction past with
  | nil => simp only [feedbackAt, Circuit.circuit_id_size, List.length_nil, Nat.mul_zero,
      Nat.add_zero, le_rfl]
  | cons previous rest ih =>
    have currentBound := one_feedback_static_size_le (operations := operations)
      (services := services) ports current previous
    rw [feedbackAt, Circuit.circuit_seq_size, List.length_cons]
    omega

private lemma prior_feedback_static_size_le (ports : Ports ctx total active)
    (digits : List (Fin active)) :
    (priorFeedback (operations := operations) (services := services) ports digits).size ≤
      1 + digits.length * (2 + 6 * (previousPositions total).length) := by
  induction digits with
  | nil => simp only [priorFeedback, Circuit.circuit_id_size, List.length_nil, Nat.zero_mul,
      Nat.add_zero, le_rfl]
  | cons current rest ih =>
    have head := feedback_at_static_size_le (operations := operations) (services := services)
      ports current (previousPositions total)
    rw [priorFeedback, Circuit.circuit_seq_size, List.length_cons, Nat.succ_mul]
    omega

private lemma lifted_inverse_static_size_le {allocate : Bool} (ports : Ports ctx total active) :
    (liftedInverse (operations := operations) (services := services)
      (allowAllocation := allocate) ports).size ≤
      4 + active * (17 + 6 * (previousPositions total).length + 4 * active) := by
  have feedback := prior_feedback_static_size_le (operations := operations)
    (services := services) ports (List.finRange active)
  rw [List.length_finRange] at feedback
  have read := readout_static_size_le (operations := operations) (services := services)
    active active le_rfl ports
  rw [liftedInverse, Circuit.circuit_embed_size, inverseCode, Circuit.circuit_seq_size]
  simp only [Nat.mul_add] at feedback read ⊢
  omega

end

end QuantumAlg.QuantumFourierTransform.Semiclassical.Window

/-! # Each actual selected window charges its reset and complete inverse syntax -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution EncodedBit Arithmetic.Point.Window.Sampling.Recovery
open QuantumFourierTransform.Semiclassical.Window
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Query.Sparse.Sequence

private lemma window_reset_static_le {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (destination : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    (actualWindowResetCode ports destination services).size ≤ 2 + 8 * active := by
  let step (bit : Fin active) : Circuit (StoredWordInput.model services) ctx ctx false :=
    QuditShift.resetCircuit (ports.wires bit)
      (QubitReadouts.outputAt _ (ports.qubits bit) destination)
      (QuditShift.qubitRealizations _ _ (ports.qubits bit) .empty)
      BitWord.model services false
  have each (bit : Fin active) : (step bit).size ≤ 7 :=
    qubit_reset_size_le (ports.wires bit) (ports.qubits bit) _ services
  have range := Circuit.forRange_size_le active 7 step each
  change 1 + (Circuit.forRange active step).size ≤ _
  exact (Nat.add_le_add_left range 1).trans_eq (by omega)

private lemma window_inverse_static_le {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (services : ClassicalOracleModel) (bounded : active ≤ 16) :
    (liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports).size ≤ 4 + 16 * (17 + 6 * (total * 2) + 4 * 16) := by
  have slots : (previousPositions total).length = total * 2 := by
    simp [previousPositions, List.length_flatMap, Nat.mul_two]
  have inverse := lifted_inverse_static_size_le (operations := BitWord.model) (services := services)
    (allocate := true) ports
  rw [slots] at inverse
  exact inverse.trans (Nat.add_le_add_left
    (Nat.mul_le_mul bounded (Nat.add_le_add_left (Nat.mul_le_mul_left 4 bounded) _)) 4)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
