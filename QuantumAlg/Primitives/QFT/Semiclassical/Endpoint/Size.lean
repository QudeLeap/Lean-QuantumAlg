/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.QFT.Semiclassical.Endpoint.Construction
public import QuantumAlg.Core.Execution.Circuit.Size
import QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Primitives.QFT.Semiclassical.Endpoint.Construction
import all QuantumAlg.Primitives.QFT.Semiclassical.Refined.Construction
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Core.Execution.Circuit.Switch
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Exact static size of the native semiclassical Fourier execution -/

namespace QuantumAlg.QuantumFourierTransform.Semiclassical

open Execution UnitaryCircuit

noncomputable section

namespace Refined

variable {ctx : RuntimeCtx .quantum}

private lemma phasePrefix_size (inverse : Bool) {n : Nat}
    (wires : Fin n ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (count : Nat) (bounded : count ≤ n) :
    (phasePrefix inverse wires qubits count bounded).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count induction =>
      rw [phasePrefix, unitaryCircuit_seq_size, induction]
      have leaf : (SemiclassicalFourierGate.phaseAt ctx.quantumLayout .empty
          (signedPhaseAngle inverse count) (wires ⟨count, Nat.lt_of_succ_le bounded⟩)
          (qubits ⟨count, Nat.lt_of_succ_le bounded⟩)).size = 1 := rfl
      rw [leaf]
      omega

private lemma feedbackCode_size (inverse : Bool) {n : Nat}
    (wires : Fin n ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    {dimension : ℕ+} (binary : dimension = 2) (output : CWriteRef ctx (.finite dimension)) :
    (feedbackCode inverse wires qubits output).size = 2 * n + 5 := by
  subst dimension
  let zero : Fin ((2 : ℕ+) : Nat) := 0
  let one : Fin ((2 : ℕ+) : Nat) := 1
  have zeroBit : ¬ zero.val = 1 := by decide
  have oneBit : one.val = 1 := by decide
  have zeroSize :
      (selectedPhase (dimension := 2) inverse wires qubits (.finite zero)).size = 1 := by
    change (if zero.val = 1 then phaseLayer inverse wires qubits
      else identity SemiclassicalFourierGate.model .empty ctx.quantumLayout).size = 1
    simp only [zeroBit, ↓reduceIte, unitaryCircuit_identity_size]
  have oneSize :
      (selectedPhase (dimension := 2) inverse wires qubits (.finite one)).size = 2 * n + 1 := by
    change (if one.val = 1 then phaseLayer inverse wires qubits
      else identity SemiclassicalFourierGate.model .empty ctx.quantumLayout).size = 2 * n + 1
    simp only [oneBit, ↓reduceIte, phaseLayer, phasePrefix_size]
  change 1 +
    (1 + (selectedPhase (dimension := 2) inverse wires qubits (.finite zero)).size) +
    (1 + (selectedPhase (dimension := 2) inverse wires qubits (.finite one)).size) = 2 * n + 5
  rw [zeroSize, oneSize]
  omega

/-- Both static feedback arms contribute at every measured qubit. -/
lemma adaptive_code_size (inverse : Bool) (n : Nat) (wires : Fin n ↪ Fin ctx.systemCount)
    (qubits : ∀ i, (ctx.quantumLayout.wire (wires i)).dimension = 2)
    (outputs : ∀ i, CWriteRef ctx (.finite (ctx.quantumLayout.wire (wires i)).dimension)) :
    (code inverse n wires qubits outputs).size = n * n + 10 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n induction =>
      have hadamardSize : (SemiclassicalFourierGate.hadamardAt ctx.quantumLayout .empty
          (wires 0) (qubits 0)).size = 1 := rfl
      rw [code]
      simp only [Circuit.circuit_seq_size, Circuit.circuit_unitary_size, hadamardSize,
        Circuit.circuit_measureZ_size, feedbackCode_size _ _ _ (qubits 0), induction]
      ring

end Refined

namespace Endpoint

/-- Count every retained cell, both stored feedback arms, and the identity placement. -/
lemma complete_code_size (inverse : Bool) (n : Nat) :
    (completeCode inverse n).size = n * n + 12 * n + 4 := by
  rw [completeCode, Circuit.circuit_seq_size, Circuit.circuit_embed_size,
    MeasurementCells.allocate_size,
    body, Refined.adaptive_code_size]
  omega

/-- Both binary arms, every addressed phase, every measurement, and allocation are stored. -/
public lemma algorithm_codeSize (inverse : Bool) (n : Nat) :
    (algorithm inverse n).run.code.size = n * n + 12 * n + 4 := by
  exact complete_code_size inverse n

end Endpoint

end

end QuantumAlg.QuantumFourierTransform.Semiclassical
