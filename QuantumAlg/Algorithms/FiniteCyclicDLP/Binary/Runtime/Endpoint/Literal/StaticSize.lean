/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.PrepareOwned.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Cells
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Workspace
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Schedule
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.QFT.Source.Size

/-! # The stored binary program fits a literal arithmetic size bound -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController OrderPreparation.Runtime Gate.ClassicalMask
open ClassicalFiniteGroupOracle

private def staticSizeFormula (n t elements : Nat) : Nat :=
  let k := 4608 * (n + 1)
  let count := Nat.size k
  let bank := 30 + 16 * (n + 1) + (n + 1) * (4 * (n + 1) + 26) +
    ((n + 1) * (n + 1)) * (128 + 40 * (n + 1) + 1)
  let preparation := 2 * (10 + 4 * (n + 1)) + 10 + 2 * bank
  let qft := 22 * (t * t + 4 * t + 2 * (t / 2) + 4)
  let round := preparation + 14 + 2 * qft + 2 * (t + t) + 8 * (2 * t + n)
  let literal := 4 * Nat.max (2 * t + 3) (Nat.size (2 * n)) + 3
  let retry := 30 + 6 * literal + (2 * n + 1) * (13 + literal)
  let pair := elements - 1 + elements
  let select := 4 * count + 7
  let recovery := 7 + k * (6 + (294 + 12 * t + t * (5 + pair) + pair) + select)
  8 + 2 * (k * (t + t)) + 2 + 16 +
    (13 + 4 * (n + 1) + retry + k * (round + select) + recovery)

private lemma length_flatMap_le {α β : Type} (f : α → List β) (bound : Nat)
    (bounded : ∀ value, (f value).length ≤ bound) (values : List α) :
    (values.flatMap f).length ≤ values.length * bound := by
  induction values with
  | nil => simp
  | cons value rest below =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      Nat.add_comm] using Nat.add_le_add (bounded value) below

private lemma slotPairs_length_le (n : Nat) :
    (slotPairs n).length ≤ (n + 1) * (n + 1) := by
  unfold slotPairs
  have bounded (lower : Fin (n + 1)) : (slotRow lower).length ≤ n + 1 := by
    simpa only [slotRow, List.length_finRange] using
      (List.length_filterMap_le (slotOfUpper lower) (List.finRange (n + 1)))
  simpa only [List.length_finRange] using
    (length_flatMap_le slotRow (n + 1) bounded (List.finRange (n + 1)))

private lemma owned_preparation_literal_le (geometry : Geometry) :
    ownedPreparationSize geometry ≤
      let n := geometry.orderWidth
      2 * (10 + 4 * (n + 1)) + 10 + 2 *
        (30 + 16 * (n + 1) + (n + 1) * (4 * (n + 1) + 26) +
          ((n + 1) * (n + 1)) * (128 + 40 * (n + 1) + 1)) := by
  let n := geometry.orderWidth
  have bankBound := Nat.add_le_add_left
    (Nat.mul_le_mul_right (gapSlotSize n + 1) (slotPairs_length_le n))
    (30 + 16 * (n + 1) + (n + 1) * (4 * (n + 1) + 26))
  have cells : (prepareOwnedShapes geometry).length = 2 * (10 + 4 * (n + 1)) := by
    simp only [prepareOwnedShapes, bankWorkShapes, bankScalarShapes, suffixShapes, copyShapes,
      List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
    omega
  change (prepareOwnedShapes geometry).length + 10 + 2 * bankSize n ≤ _
  rw [cells]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 bankBound) _

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma literal_budget_le_static_formula :
    literalBudget geometry G ≤
      staticSizeFormula geometry.orderWidth geometry.phaseWidth (cardinality G) := by
  let n := geometry.orderWidth
  let t := geometry.phaseWidth
  let k := capacity geometry
  let qft := QuantumFourierTransform.Native.inverseCodeSize t
  have prepared := owned_preparation_literal_le geometry
  have round := Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right prepared 14)
      (2 * qft)) (2 * (t + t))) (8 * (2 * t + n))
  have sampled := Nat.mul_le_mul_left k (Nat.add_le_add_right round (4 * countBits n + 7))
  have scopeBound := Nat.add_le_add_right (Nat.add_le_add_left sampled
    (13 + 4 * (n + 1) + codeSizeLimit n t)) (storedRecoverySize geometry G)
  have controls : (controlShapes geometry ++ retryShapes geometry).length = 16 := by
    simp [controlShapes, retryShapes, frameShapes]
  unfold literalBudget
  rw [controls]
  exact Nat.add_le_add_left scopeBound (8 + 2 * (k * (t + t)) + 2 + 16)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
