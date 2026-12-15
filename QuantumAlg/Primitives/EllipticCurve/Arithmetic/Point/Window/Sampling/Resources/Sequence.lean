/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Time

/-! # Resources of the literal chronological list of windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  (window : WindowIndex totalBits → WindowCircuit ctx operations services)

/-- The indexed loop and the chronological list have the same complete circuit. -/
private lemma sequenceCode_finRange (count : Nat) (index : Fin count → WindowIndex totalBits) :
    sequenceCode window ((List.finRange count).map index) =
      Circuit.forRange count (fun position => window (index position)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    exact congrArg (fun tail => (window (index 0)).seq tail)
      (ih (fun position => index position.succ))

variable (event : Resource.Event (.quantum AlgorithmGate.model .empty operations services))
  (cost : WindowIndex totalBits → Nat)

/-- Every projected event follows the same returned paths and terminal identity. -/
private lemma sequenceCode_event_count (windows : List (WindowIndex totalBits))
    (child : ∀ index path, ResourcePool.count event ((window index).resourcePool path) =
      cost index)
    (path : (sequenceCode window windows).Path) :
    ResourcePool.count event ((sequenceCode window windows).resourcePool path) =
      (windows.map cost).sum := by
  induction windows with
  | nil => simp [sequenceCode, Circuit.resourcePool, Circuit.eventTrace]
  | cons index rest ih =>
    exact (Circuit.resourcePool_count_seq (window index) (sequenceCode window rest) event
      path).trans (congrArg₂ Nat.add (child index path.1) (ih path.2))

/-- Independent budgets add along the actual chronological sequence. -/
private lemma sequenceCode_event_count_le (windows : List (WindowIndex totalBits))
    (child : ∀ index path, ResourcePool.count event ((window index).resourcePool path) ≤
      cost index)
    (path : (sequenceCode window windows).Path) :
    ResourcePool.count event ((sequenceCode window windows).resourcePool path) ≤
      (windows.map cost).sum := by
  induction windows with
  | nil => simp [sequenceCode, Circuit.resourcePool, Circuit.eventTrace]
  | cons index rest ih =>
    exact (Circuit.resourcePool_count_seq (window index) (sequenceCode window rest) event
      path).le.trans (Nat.add_le_add (child index path.1) (ih path.2))

/-- Dependence time adds the actual child time of each successive selected path. -/
private lemma sequenceCode_quantumTime_le (windows : List (WindowIndex totalBits))
    (child : ∀ index path, (window index).quantumTime path ≤ cost index)
    (path : (sequenceCode window windows).Path) :
    (sequenceCode window windows).quantumTime path ≤ (windows.map cost).sum := by
  induction windows with
  | nil => exact (Circuit.quantumTime_id
      (model := .quantum AlgorithmGate.model .empty operations services)
      (allowAllocation := true) ctx path).le
  | cons index rest ih =>
    exact (Circuit.quantumTime_seq (window index) (sequenceCode window rest)
      path.1 path.2).le.trans (Nat.add_le_add (child index path.1) (ih path.2))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
