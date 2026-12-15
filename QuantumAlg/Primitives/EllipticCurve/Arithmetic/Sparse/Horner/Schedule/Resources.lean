/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.HornerScan
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn

/-! # Symbolic resource fold laws extracted from the actual Horner schedule -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner.Schedule

noncomputable section

open QuantumAlg.EncodedBit GateSpec

lemma first_sum {count : Nat} (values : Fin (count + 1) → Nat)
    (first rest : Nat)
    (laws : ∀ index, values index = if index.val = 0 then first else rest) :
    (List.ofFn values).sum = first + count * rest := by
  have same : values =
      (fun index : Fin (count + 1) => if index.val = 0 then first else rest) := funext laws
  rw [same, List.ofFn_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, List.sum_cons, List.ofFn_const, List.sum_replicate, nsmul_eq_mul]
  rfl

lemma count_fold {count : Nat} {layout : QuantumLayout count}
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (programs : List (UnitaryCircuit AlgorithmGate.model .empty layout)) :
    ResourcePool.count focus
        (programs.foldr UnitaryCircuit.seq
          (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).eventCost =
      (programs.map (fun program => ResourcePool.count focus program.eventCost)).sum := by
  induction programs with
  | nil => exact ResourcePool.count_zero focus
  | cons first rest ih =>
      exact (ResourcePool.count_add focus first.eventCost _).trans
        (congrArg (fun amount => ResourcePool.count focus first.eventCost + amount) ih)

lemma count_ofFn {count : Nat} {layout : QuantumLayout count}
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) {stages : Nat}
    (programs : Fin (stages + 1) → UnitaryCircuit AlgorithmGate.model .empty layout)
    (first rest : Nat)
    (laws : ∀ index, ResourcePool.count focus (programs index).eventCost =
      if index.val = 0 then first else rest) :
    ResourcePool.count focus
        ((List.ofFn programs).foldr UnitaryCircuit.seq
          (UnitaryCircuit.identity AlgorithmGate.model .empty layout)).eventCost =
      first + stages * rest := by
  refine (count_fold focus (List.ofFn programs)).trans ?_
  rw [← List.ofFn_comp']
  exact first_sum _ first rest laws

lemma conditional_count {count : Nat} {layout : QuantumLayout count}
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (first : Prop) [Decidable first]
    (doubling addition : UnitaryCircuit AlgorithmGate.model .empty layout)
    (doubleCount addCount : Nat)
    (doubleLaw : ResourcePool.count focus doubling.eventCost = doubleCount)
    (addLaw : ResourcePool.count focus addition.eventCost = addCount) :
    ResourcePool.count focus
        (if first then addition else UnitaryCircuit.seq doubling addition).eventCost =
      if first then addCount else doubleCount + addCount := by
  by_cases selected : first
  · simpa only [selected, ↓reduceIte] using addLaw
  · simp only [selected, ↓reduceIte, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
      doubleLaw, addLaw]

open QuantumAlg.MAU.Multiplication.HornerScan (scan)

/-- Count any event of the actual fixed-frame circuit, including the latch and unlatch
    within each selected addition. Separate inverse traversals are charged outside the scan. -/
lemma scan_count {q w : Nat} {layout : QuantumLayout q}
    (event : Resource.Event (.quantum AlgorithmGate.model .empty))
    (double : UnitaryCircuit AlgorithmGate.model .empty layout)
    (stage : Fin w → UnitaryCircuit AlgorithmGate.model .empty layout)
    (cost : Nat) (uniform : ∀ i, ResourcePool.count event (stage i).eventCost = cost) :
    ResourcePool.count event
        (scan (UnitaryCircuit.identity AlgorithmGate.model .empty layout)
          UnitaryCircuit.seq double w stage).eventCost =
      w * cost + (w - 1) * ResourcePool.count event double.eventCost := by
  cases w with
  | zero =>
    simp only [scan, List.ofFn_zero, List.foldr_nil, UnitaryCircuit.identity_eventCost,
      ResourcePool.count_zero, Nat.zero_mul, Nat.zero_sub, Nat.add_zero]
  | succ n =>
    refine (count_ofFn (stages := n) event
      _ cost (ResourcePool.count event double.eventCost + cost) ?_).trans ?_
    · intro i
      exact conditional_count event (i.val = 0)
        double (stage i) _ _ rfl (uniform i)
    · simp only [Nat.succ_mul, Nat.succ_sub_one, Nat.mul_add]
      omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner.Schedule
