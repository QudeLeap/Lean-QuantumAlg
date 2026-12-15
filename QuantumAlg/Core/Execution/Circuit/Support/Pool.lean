/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Path
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Base.Accounting.Weighted
import Mathlib.Data.Multiset.Filter

/-! # Coordinate bounds on the real supported paths of a finite sequence -/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

variable {model : ExecutionModel} {allowAllocation : Bool} {Reference : Register}
  {ctx : RuntimeCtx model.kind} {History : Type} [Fintype History]

/-- The actual ledger restricted to independently selected native coordinates. -/
def projectedPool {pre post : RuntimeCtx model.kind}
    (keep : Resource.Event model → Bool) (code : Circuit model pre post allowAllocation)
    (path : code.Path) : ResourcePool model :=
  ResourcePool.ofList ((code.eventTrace path).filter keep)

/-- Projection of an actual chronological sequence preserves addition of the two real ledgers. -/
lemma projectedPool_seq {pre middle post : RuntimeCtx model.kind}
    (keep : Resource.Event model → Bool)
    (first : Circuit model pre middle allowAllocation)
    (second : Circuit model middle post allowAllocation)
    (path : (first.seq second).Path) :
    projectedPool keep (first.seq second) path =
      projectedPool keep first path.1 + projectedPool keep second path.2 := by
  change ResourcePool.ofList
    (List.filter keep (first.eventTrace path.1 ++ second.eventTrace path.2)) =
      ResourcePool.ofList ((first.eventTrace path.1).filter keep) +
        ResourcePool.ofList ((second.eventTrace path.2).filter keep)
  rw [List.filter_append, ResourcePool.ofList_append]

/-- Restricting an actual ledger preserves the corresponding independent coordinate bounds. -/
lemma projectedPool_le_filter {pre post : RuntimeCtx model.kind}
    (keep : Resource.Event model → Bool) (code : Circuit model pre post allowAllocation)
    (path : code.Path) (bound : ResourcePool model) (leBound : code.resourcePool path ≤ bound) :
    projectedPool keep code path ≤ bound.filter (fun event => keep event = true) :=
  Multiset.filter_le_filter _ leBound

/-- The selected coordinate cardinality is the sum of the corresponding zero-one weights. -/
lemma filter_card_eq_weightedCount (keep : Resource.Event model → Bool)
    (pool : ResourcePool model) :
    (pool.filter (fun event => keep event = true)).card =
      ResourcePool.weightedCount (fun event => if keep event then 1 else 0) pool := by
  induction pool using Multiset.induction_on with
  | empty => rfl
  | cons event rest earlier =>
      rw [ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons]
      change (Multiset.filter (fun item => keep item = true) (event ::ₘ rest)).card =
        (if keep event then 1 else 0) +
          ResourcePool.weightedCount (fun item => if keep item then 1 else 0) rest
      rw [← earlier]
      cases selected : keep event
      · simp [selected]
      · simp [selected, Nat.add_comm]

/-- An independent zero weight leaves no selected event on any real bounded path. -/
lemma projectedPool_eq_zero_of_weight {pre post : RuntimeCtx model.kind}
    (keep : Resource.Event model → Bool) (code : Circuit model pre post allowAllocation)
    (path : code.Path) (bound : ResourcePool model) (fits : code.resourcePool path ≤ bound)
    (zero : ResourcePool.weightedCount (fun event => if keep event then 1 else 0) bound = 0) :
    projectedPool keep code path = 0 := by
  have empty : bound.filter (fun event => keep event = true) = 0 :=
    Multiset.card_eq_zero.mp ((filter_card_eq_weightedCount keep bound).trans zero)
  exact le_antisymm ((projectedPool_le_filter keep code path bound fits).trans_eq empty) zero_le

/-- Preparation and measurements survive the native quantum projection as physical events. -/
def keepQuantumEvent : Resource.Event model → Bool
  | .classicalOperation _ | .classicalQuery _ => false
  | _ => true

/-- This coordinate weight counts preparations and measurements as well as gates and queries. -/
def quantumLedgerWeight (event : Resource.Event model) : Nat :=
  if keepQuantumEvent event then 1 else 0

/-- A preserved real block invariant gives an independent projected envelope for the full range. -/
lemma forRange_supported_projectedPool_le (environment : model.Environment)
    (keep : Resource.Event model → Bool)
    (invariant : ∀ {H : Type} [Fintype H], State ctx Reference (model.HiddenState × H) → Prop)
    (count : Nat) (body : Fin count → Circuit model ctx ctx allowAllocation)
    (bound : ResourcePool model)
    (preserve : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      invariant ((body index).execute environment Reference initial))
    (stepPool : ∀ index {H : Type} [Fintype H] initial, invariant (H := H) initial →
      ∀ output, 0 < (((body index).execute environment Reference initial).block output).mass →
        projectedPool keep (body index) output.2.2.2 ≤ bound)
    (incoming : State ctx Reference (model.HiddenState × History))
    (ready : invariant incoming)
    (result : Store ctx × (model.HiddenState × (History × (forRange count body).Path)))
    (positive : 0 < (((forRange count body).execute environment Reference incoming).block
      result).mass) :
    projectedPool keep (forRange count body) result.2.2.2 ≤ count • bound := by
  induction count generalizing History with
  | zero =>
      change (0 : ResourcePool model) ≤ 0
      exact le_rfl
  | succ count earlier =>
      let head := body 0
      let tail := forRange count (fun index => body index.succ)
      obtain ⟨⟨first, firstPositive, firstPath⟩, second, secondPositive, secondPath⟩ :=
        seq_path_support environment head tail incoming result positive
      have firstBound := stepPool 0 incoming ready first firstPositive
      have secondBound := earlier (fun index => body index.succ) (fun index => preserve index.succ)
        (fun index => stepPool index.succ) (head.execute environment Reference incoming)
        (preserve 0 incoming ready) second secondPositive
      let selected : (head.seq tail).Path := result.2.2.2
      have left : projectedPool keep head selected.1 ≤ bound := firstPath ▸ firstBound
      have right : projectedPool keep tail selected.2 ≤ count • bound := secondPath ▸ secondBound
      have scale : (count + 1) • bound = count • bound + bound := by rw [succ_nsmul]
      exact (projectedPool_seq keep head tail selected).trans_le
        ((add_le_add left right).trans_eq ((add_comm bound _).trans scale.symm))

end

end QuantumAlg.Circuit
