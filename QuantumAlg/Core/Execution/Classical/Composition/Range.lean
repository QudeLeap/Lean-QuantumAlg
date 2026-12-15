/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Classical.Composition.Range.Record
public import QuantumAlg.Core.Execution.Circuit.Restoration
public import QuantumAlg.Core.Execution.Borrowed.State
public import QuantumAlg.Core.Execution.Trace
public import QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Trace.Bounds

/-!
# Actual indexed finite sequences

An indexed sequence contains the existing circuits in increasing finite-index
order. Its record follows their actual intermediate stores and paths; the
interpreter equation requires each body's complete actual execution equation.
Native events add in order, while resident and auxiliary storage take maxima.
-/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
variable {allowAllocation : Bool}

/-- Every actual resource coordinate meets the uniform independent allowance per invocation. -/
public lemma forRange_pool_le (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (budget : ResourcePool model) (bounds : ∀ index path, (body index).resourcePool path ≤ budget)
    (path : (forRange count body).Path) :
    (forRange count body).resourcePool path ≤ ResourcePool.scale count budget := by
  induction count with
  | zero => exact le_rfl
  | succ count ih =>
      change ResourcePool.ofList ((body 0).eventTrace path.1 ++
        (forRange count (fun index => body index.succ)).eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (bounds 0 path.1)
        (ih _ (fun index => bounds index.succ) path.2)

/-- The event count adds each indexed invocation's independent allowance. -/
public lemma forRange_eventCount_le (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (budget : Nat)
    (bounds : ∀ index path, ((body index).eventTrace path).length ≤ budget)
    (path : (forRange count body).Path) :
    ((forRange count body).eventTrace path).length ≤ count * budget := by
  induction count with
  | zero => simp [forRange, Circuit.eventTrace]
  | succ count ih =>
      change ((body 0).eventTrace path.1 ++
        (forRange count (fun index => body index.succ)).eventTrace path.2).length ≤ _
      rw [List.length_append, Nat.succ_mul, Nat.add_comm (count * budget)]
      exact Nat.add_le_add (bounds 0 path.1)
        (ih _ (fun index => bounds index.succ) path.2)

/-- Every actual path includes all indexed dependency depths in their original order. -/
public lemma forRange_depth_le (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (budget : Nat)
    (bounds : ∀ index path, (body index).depth (fun _ => 1) path ≤ budget)
    (path : (forRange count body).Path) :
    (forRange count body).depth (fun _ => 1) path ≤ count * budget := by
  induction count with
  | zero => simp [forRange, Circuit.depth, Circuit.eventDepth]
  | succ count ih =>
      change (body 0).depth (fun _ => 1) path.1 +
        (forRange count (fun index => body index.succ)).depth (fun _ => 1) path.2 ≤ _
      rw [Nat.succ_mul, Nat.add_comm (count * budget)]
      exact Nat.add_le_add (bounds 0 path.1)
        (ih _ (fun index => bounds index.succ) path.2)

/-- A common resident allowance includes the entry context and every actual component scope. -/
public lemma forRange_resident_le (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (budget : SpacePool model.kind) (entry : ctx.residentSpace ≤ budget)
    (bounds : ∀ index path, (body index).peakResidentSpace path ≤ budget)
    (path : (forRange count body).Path) :
    (forRange count body).peakResidentSpace path ≤ budget := by
  induction count with
  | zero =>
      apply peakResidentSpace_le_of_visited
      intro visited present
      have same : visited = ctx := List.mem_singleton.mp present
      simpa only [same] using entry
  | succ count ih =>
      refine (peakResidentSpace_seq (body 0)
        (forRange count (fun index => body index.succ)) path).le.trans ?_
      exact SpacePool.max_le (bounds 0 path.1)
        (ih _ (fun index => bounds index.succ) path.2)

/-- A common auxiliary allowance includes the entry roles and every actual component scope. -/
public lemma forRange_auxiliary_le (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (budget : SpacePool model.kind) (entry : ctx.auxiliarySpace ≤ budget)
    (bounds : ∀ index path, (body index).peakAuxiliarySpace path ≤ budget)
    (path : (forRange count body).Path) :
    (forRange count body).peakAuxiliarySpace path ≤ budget := by
  induction count with
  | zero =>
      apply peakAuxiliarySpace_le_of_visited
      intro visited present
      have same : visited = ctx := List.mem_singleton.mp present
      simpa only [same] using entry
  | succ count ih =>
      refine (peakAuxiliarySpace_seq (body 0)
        (forRange count (fun index => body index.succ)) path).le.trans ?_
      exact SpacePool.max_le (bounds 0 path.1)
        (ih _ (fun index => bounds index.succ) path.2)

/-- Actual component restoration composes jointly with an arbitrary external reference. -/
public lemma forRange_borrowedRestored (count : Nat)
    (body : Fin count → Circuit model ctx ctx allowAllocation)
    (environment : model.Environment)
    (Reference : Register)
    (restored : ∀ index {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
      (body index).BorrowedRestored Reference state
        ((body index).execute environment Reference state))
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (forRange count body).BorrowedRestored Reference state
      ((forRange count body).execute environment Reference state) := by
  induction count generalizing History with
  | zero =>
      exact borrowedRestored_id (allowAllocation := allowAllocation) (model := model) (ctx := ctx)
        (environment := environment) (Reference := Reference) (H := History) state
  | succ count ih =>
      apply borrowedRestored_seq
      · exact restored 0 state
      · exact ih _ (fun index => restored index.succ) _

end

end QuantumAlg.Circuit
