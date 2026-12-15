/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.HornerScan
import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Stage

/-!
# Actual saved-history shift-and-add modular multiplication

A public zero-bit scan is empty. A one-bit scan performs one coherent native
addition. Each further bit first adds its selected source, saves a doubled
source with actual gates, executes the smaller scan and reverses the saving
syntax. The old source is never discarded, including for even moduli.
-/

namespace QuantumAlg.MAU.Multiplication.RuntimeModulus

noncomputable section

open QuantumAlg.MAU.Multiplication.HornerScan (scan scan_step)

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding

namespace Padded

abbrev ListAt (n k : Nat) := List (GateSpec (encoding n k))
abbrev Finish (n : Nat) := ∀ k, ListAt n k → ListAt n k

/-- The current bit selects an addition on the present frame. -/
private def select (n : Nat) (rest : Finish n) : Finish n
  | 0, prior => rest 0 prior
  | k + 1, prior => rest (k + 1) (prior ++ selectedGates n k)

/-- A doubling saves the source, calls the remaining stages on the next smaller physical
    frame and reverses the actual save. No inverse of two is needed. -/
private def double (n : Nat) (rest : Finish n) : Finish n
  | 0, prior => prior
  | 1, prior => prior
  | k + 2, prior => prior ++ prepareGates n (k + 1) ++
      liftGates n (k + 1) (rest (k + 1) []) ++ (prepareGates n (k + 1)).reverse

def product (n k : Nat) : ListAt n k :=
  scan id Function.comp (double n) k (fun _ => select n) (fun _ => id) k []

private lemma product_next (n k : Nat) :
    product n (k + 2) = selectedGates n (k + 1) ++ prepareGates n (k + 1) ++
      liftGates n (k + 1) (product n (k + 1)) ++ (prepareGates n (k + 1)).reverse := by
  unfold product
  rw [scan_step _ _ (fun _ _ _ => rfl)]
  simp only [Function.comp_apply, select, List.nil_append, double]

lemma product_one (n : Nat) : product n 1 = selectedGates n 0 := by
  simp only [product, scan, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    ↓reduceIte, List.foldr_cons, List.foldr_nil,
    Function.comp_apply, select, List.nil_append, id_eq]

end Padded

/-- Only word width and scan capacity generate this literal native list. -/
def gates (n count : Nat) : List (GateSpec (encoding n count)) := Padded.product n count

lemma gates_zero (n : Nat) : gates n 0 = [] := rfl

lemma gates_one (n : Nat) : gates n (Nat.succ 0) = selectedGates n 0 := Padded.product_one n

lemma gates_next (n k : Nat) :
    gates n (Nat.succ (Nat.succ k)) = selectedGates n (k + 1) ++ prepareGates n (k + 1) ++
      liftGates n (k + 1) (gates n (k + 1)) ++ (prepareGates n (k + 1)).reverse :=
  Padded.product_next n k

/-- Mathematical action of the actual list, on every canonical or slack label. -/
def step (n count : Nat) : Registers n count → Registers n count := stepList (gates n count)

def program (n count : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding n count).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (gates n count)

/-- Full phase-correct native action retains the complete physical frame. -/
lemma program_realizes (n count : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding n count) (program n count) environment (step n count) :=
  realizesList (QubitLayout.canonical _) .empty (gates n count) environment

lemma zero_step (n : Nat) (state : Registers n 0) : step n 0 state = state := rfl

/-- Expose sequencing without reducing any native arithmetic body or packed input label. -/
lemma more_step (n count : Nat) (state : Registers n (count + 2)) :
    step n (count + 2) state =
      stepList (prepareGates n (count + 1)).reverse
        (stepList (liftGates n (count + 1) (gates n (count + 1)))
          (stepList (prepareGates n (count + 1))
            (stepList (selectedGates n (count + 1)) state))) := by
  rw [step, gates_next, stepList_append, stepList_append, stepList_append]

/-- The paid literal native inverse restores all labels, with no input promise. -/
lemma reverse_restores (n count : Nat) (state : Registers n count) :
    stepList (gates n count).reverse (step n count state) = state :=
  stepList_reverse_stepList (gates n count) state

/-- Every original multiplier bit is an actual retained quantum coordinate. -/
def multiplierValue (n : Nat) : (count : Nat) → Registers n count → Nat
  | 0, _ => 0
  | count + 1, state => state.2.2.1.toNat + 2 * multiplierValue n count state.1

lemma multiplierValue_lt (n count : Nat) (state : Registers n count) :
    multiplierValue n count state < 2 ^ count := by
  induction count with
  | zero => simp only [multiplierValue, pow_zero]; omega
  | succ count ih =>
      have smaller := ih state.1
      have bitBound : state.2.2.1.toNat ≤ 1 := by cases state.2.2.1 <;> decide
      rw [multiplierValue, pow_succ]
      omega

/-- All natively supplied history words are real zero-valued quantum words. -/
def CleanHistory (n : Nat) : (count : Nat) → Registers n count → Prop
  | 0, _ => True
  | count + 1, state => CleanHistory n count state.1 ∧ state.2.1.val = 0

/-- The entire original source, accumulator and arbitrary bank remain untouched when disabled. -/
lemma controlled_inactive (n count : Nat) (state : Registers n count) (work : Bool) :
    stepList (ExternalWord.gates (encoding n count) (gates n count))
      (state, (false, work)) = (state, (false, work)) := by
  rw [ExternalWord.gates_step, ExternalWord.step]
  rfl

/-- Actual coherent outer control uses two extra supplied systems with restored dirty work. -/
def controlledProgram (n count : Nat) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (ExternalWord.encoding (encoding n count)).width).toQuantum :=
  ExternalWord.program (encoding n count) (gates n count)

lemma controlled_realizes (n count : Nat) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (ExternalWord.encoding (encoding n count))
      (controlledProgram n count) environment
      (fun state => (if state.2.1 then step n count state.1 else state.1, state.2)) :=
  ExternalWord.program_realizes (encoding n count) (gates n count) environment

lemma frame_width (n count : Nat) : (encoding n count).width = 3 * n + 2 + count * (n + 2) := by
  induction count with
  | zero =>
      simpa only [encoding, nativeEncoding, Nat.zero_mul, Nat.add_zero] using
        QuantumAlg.MAU.ModularAddition.RuntimeModulus.body_width n
  | succ count ih =>
      change (encoding n count).width + (n + (1 + 1)) = _
      rw [ih]
      simp only [Nat.succ_mul, Nat.zero_mul]
      omega

end

end QuantumAlg.MAU.Multiplication.RuntimeModulus
