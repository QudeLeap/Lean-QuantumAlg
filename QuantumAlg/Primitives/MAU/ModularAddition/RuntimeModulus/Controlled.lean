/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.ModularAddition.RuntimeModulus.Resources

/-!
# Coherent native addition with an actual quantum modulus and retained control

Every word is a quantum register. The program depends only on the public
width. Both borrowed bits are supplied real coordinates and are restored
on the complete label, including inactive control and noncanonical labels.
-/

namespace QuantumAlg.MAU.ModularAddition.RuntimeModulus

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding

abbrev Word (n : Nat) := Fin (2 ^ n)

def sumWord {n : Nat} (p a b : Word n) (positive : 0 < p.val) : Word n :=
  ⟨(a.val + b.val) % p.val, (Nat.mod_lt _ positive).trans p.isLt⟩

/-- The same native body restores every supplied non-result coordinate. -/
lemma body_canonical_label (n : Nat) (p a b : Word n) (borrowed : Bool)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (body n) ((p, ((a, b), false)), borrowed) =
      ((p, ((a, sumWord p a b (by omega)), false)), borrowed) := by
  have numeric := body_canonical n p a b borrowed ha hb padded
  have retained := body_retained n ((p, ((a, b), false)), borrowed)
  refine Prod.ext ?_ retained.2.2
  refine Prod.ext ?_ ?_
  · exact retained.1
  · refine Prod.ext ?_ numeric.2
    refine Prod.ext ?_ ?_
    · exact retained.2.1
    · exact Fin.ext numeric.1

namespace Controlled

abbrev Registers (n : Nat) := ExternalWord.Registers (RuntimeModulus.Registers n)

@[implicit_reducible]
def encoding (n : Nat) : BinaryLabelEncoding (Registers n) :=
  ExternalWord.encoding (RuntimeModulus.encoding n)

def gates (n : Nat) : List (GateSpec (encoding n)) :=
  ExternalWord.gates (RuntimeModulus.encoding n) (body n)

def program (n : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding n).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates n)

/-- Full-label action is coherent control, including arbitrary original lowering work. -/
lemma gates_step (n : Nat) (state : Registers n) :
    stepList (gates n) state =
      (if state.2.1 then arithmeticBody n state.1 else state.1, state.2) := by
  unfold gates encoding
  rw [ExternalWord.gates_step, ExternalWord.step, body_step]

/-- No modulus, operand, control value or borrowed value is a code-generation argument. -/
lemma program_realizes (n : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding n) (program n) environment
      (fun state =>
        (if state.2.1 then arithmeticBody n state.1 else state.1, state.2)) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty _ (gates_step n) environment

/-- Canonical selected addition retains modulus, source, control and both borrowed bits. -/
lemma canonical (n : Nat) (p a b : Word n) (borrowed selected work : Bool)
    (ha : a.val < p.val) (hb : b.val < p.val) (padded : 2 * p.val ≤ 2 ^ n) :
    stepList (gates n) (((p, ((a, b), false)), borrowed), (selected, work)) =
      (((p, ((a, if selected then sumWord p a b (by omega) else b), false)), borrowed),
        (selected, work)) := by
  unfold gates encoding
  rw [ExternalWord.gates_step, ExternalWord.step]
  cases selected <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun state => (state, (true, work)))
    (body_canonical_label n p a b borrowed ha hb padded)

/-- Independent native budgets use the already established fixed padded body counts. -/
def toffoliBudget (w : Nat) : Nat :=
  RuntimeModulus.cnotBudget w + 4 * RuntimeModulus.toffoliBudget w

def residentBudget (w : Nat) : Nat := RuntimeModulus.residentBudget w + 2

lemma resources (w : Nat) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (program (w + 1)).eventCost = toffoliBudget w ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (program (w + 1)).eventCost = 1 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
        (program (w + 1)).eventCost = 0 ∧
      (program (w + 1)).evaluatedEventDepth Resource.Event.quantumDuration =
        toffoliBudget w + 1 ∧
      (encoding (w + 1)).width = residentBudget w := by
  have counts := padded_native_counts w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ResourcePool.count _
      (ExternalWord.program (RuntimeModulus.encoding (w + 1)) (body (w + 1))).eventCost = _
    rw [ExternalWord.program_toffoli_count, counts.1, counts.2.1]
    rfl
  · change ResourcePool.count _
      (ExternalWord.program (RuntimeModulus.encoding (w + 1)) (body (w + 1))).eventCost = _
    rw [ExternalWord.program_cnot_count, counts.2.2]
  · change ResourcePool.count _
      (ExternalWord.program (RuntimeModulus.encoding (w + 1)) (body (w + 1))).eventCost = _
    exact ExternalWord.program_singleQubit_count _ _
  · change (ExternalWord.program (RuntimeModulus.encoding (w + 1))
      (body (w + 1))).evaluatedEventDepth Resource.Event.quantumDuration = _
    rw [ExternalWord.program_quantumTime, counts.1, counts.2.1, counts.2.2]
    simp only [toffoliBudget]
    omega
  · change (RuntimeModulus.encoding (w + 1)).width + (1 + 1) = _
    rw [body_width]
    simp only [residentBudget, RuntimeModulus.residentBudget]
    omega

end Controlled

end

end QuantumAlg.MAU.ModularAddition.RuntimeModulus
