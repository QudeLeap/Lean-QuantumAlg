/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Size
public import QuantumAlg.Primitives.Trotter.Circuit.Blocks
public import QuantumAlg.Primitives.Trotter.Circuit.Grouped
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Primitives.Trotter.Circuit.Blocks
import all QuantumAlg.Primitives.Trotter.Circuit.Grouped
import all QuantumAlg.Primitives.Trotter.Circuit.Ordered
import all QuantumAlg.Primitives.Trotter.Circuit.Term
import all QuantumAlg.Primitives.Trotter.PauliRotation.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size

/-!
# Stored sizes of literal product-formula circuits

Every list sequence, empty tail and physical Pauli construction contributes.
Exact iteration stores one copy of its body, independently of the number of
runtime repetitions. These bounds concern syntax nodes and preserve the
original circuit and its full scalar phase.
-/

namespace QuantumAlg.Trotter
noncomputable section
open scoped BigOperators

/-- Literal ordered execution stores every child, every sequence node and its final identity. -/
public lemma ordered_size {n : Nat} [NeZero n] (circuits : List (NativeCircuit n)) :
    (ordered circuits).size = 1 + circuits.length +
      (circuits.map UnitaryCircuit.size).sum := by
  induction circuits with
  | nil => rfl
  | cons first rest ih =>
      change 1 + first.size + (ordered rest).size =
        1 + (rest.length + 1) + (first.size + (rest.map UnitaryCircuit.size).sum)
      rw [ih]
      omega

/-- A common child bound includes all literal sequence and identity nodes. -/
public lemma ordered_size_le {n : Nat} [NeZero n]
    (circuits : List (NativeCircuit n)) (bound : Nat)
    (bounded : ∀ circuit ∈ circuits, circuit.size ≤ bound) :
    (ordered circuits).size ≤ 1 + circuits.length * (bound + 1) := by
  induction circuits with
  | nil => simp only [ordered_size, List.length_nil, List.map_nil, List.sum_nil,
      Nat.zero_mul, Nat.add_zero, le_refl]
  | cons first rest ih =>
      have head := bounded first (List.mem_cons_self ..)
      have tail := ih (fun circuit present => bounded circuit (List.mem_cons_of_mem _ present))
      change 1 + first.size + (ordered rest).size ≤
        1 + (rest.length + 1) * (bound + 1)
      nlinarith

/-- Literal term lists have a width-and-length bound independent of coefficients and time. -/
public lemma ordered_terms_size_le {n : Nat} [NeZero n]
    (terms : List (ℝ × PauliString n)) (time : ℝ) :
    (ordered (terms.map fun term => termCircuit term time)).size ≤
      1 + terms.length * (15 * n + 10) := by
  have bound := ordered_size_le (terms.map fun term => termCircuit term time) (15 * n + 9)
    (by
      intro circuit present
      obtain ⟨term, _, rfl⟩ := List.mem_map.mp present
      exact expPauli_size_le term.2 (term.1 * time))
  simpa only [List.length_map, Nat.add_assoc] using bound

/-- One stored symmetric body retains both original half-time passes. -/
public lemma second_size_le {n : Nat} [NeZero n] (H : PauliSum n) (time : ℝ) (r : Nat) :
    (second H time r).size ≤ 4 + 2 * H.terms.length * (15 * n + 10) := by
  have forward := ordered_terms_size_le H.terms (time / (r : ℝ) / 2)
  have backward := ordered_terms_size_le H.terms.reverse (time / (r : ℝ) / 2)
  simp only [List.length_reverse] at backward
  change 1 + (1 + (ordered (H.terms.map fun term =>
    termCircuit term (time / (r : ℝ) / 2))).size +
      (ordered (H.terms.reverse.map fun term =>
        termCircuit term (time / (r : ℝ) / 2))).size) ≤ _
  nlinarith

/-- Reversing the term order changes no width-and-length syntax bound. -/
public lemma blockCircuit_size_le {n : Nat} [NeZero n] (H : PauliSum n) (time : ℝ) :
    (blockCircuit H time).size ≤ 1 + H.terms.length * (15 * n + 10) := by
  simpa only [blockCircuit, List.length_reverse] using ordered_terms_size_le H.terms.reverse time

/-- A finite forward pass stores all its children and its list sequence nodes. -/
public lemma blockPass_size {n k : Nat} [NeZero n] (circuits : Fin k → NativeCircuit n) :
    (blockPass circuits).size = 1 + k + ∑ index, (circuits index).size := by
  simp only [blockPass, ordered_size, List.length_ofFn, List.map_ofFn,
    List.sum_ofFn, Function.comp_def]

/-- The reverse pass has exactly the same static size as the forward pass. -/
public lemma reverseBlockPass_size {n k : Nat} [NeZero n]
    (circuits : Fin k → NativeCircuit n) :
    (reverseBlockPass circuits).size = 1 + k + ∑ index, (circuits index).size := by
  simp only [reverseBlockPass, ordered_size, List.length_reverse, List.length_ofFn,
    List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- A common block bound includes the full forward construction. -/
public lemma blockPass_size_le {n k : Nat} [NeZero n]
    (circuits : Fin k → NativeCircuit n) (bound : Nat)
    (bounded : ∀ index, (circuits index).size ≤ bound) :
    (blockPass circuits).size ≤ 1 + k * (bound + 1) := by
  have actual := ordered_size_le (List.ofFn circuits) bound (by
    intro circuit present
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    exact bounded index)
  simpa only [blockPass, List.length_ofFn] using actual

/-- Exact repetition stores one symmetric body, including every block in both half passes. -/
public lemma secondBlocks_size {n k : Nat} [NeZero n]
    (circuits : Fin k → ℝ → NativeCircuit n) (time : ℝ) (r : Nat) :
    (secondBlocks circuits time r).size =
      4 + 2 * k + 2 * ∑ index, (circuits index (time / (r : ℝ) / 2)).size := by
  change 1 + (1 + (blockPass (fun index => circuits index (time / (r : ℝ) / 2))).size +
    (reverseBlockPass (fun index => circuits index (time / (r : ℝ) / 2))).size) = _
  rw [blockPass_size, reverseBlockPass_size]
  ring

end
namespace SymmetricSimulation

/-- Stored budget for both literal term passes and the one repeated body. -/
public def codeSizeLimit (width terms : Nat) : Nat := 6 + 2 * terms * (15 * width + 10)

/-- The exact word used by the approximation endpoint meets the stored budget. -/
public lemma algorithm_codeSize_le {n : Nat} [NeZero n] (H : PauliSum n) (time : ℝ) (r : Nat) :
    (UnitaryExecution.Owned.algorithm (second H time r)).run.code.size ≤
      codeSizeLimit n H.terms.length := by
  rw [UnitaryExecution.Owned.algorithm_codeSize]
  have body := second_size_le H time r
  unfold codeSizeLimit
  omega

end SymmetricSimulation

end QuantumAlg.Trotter
