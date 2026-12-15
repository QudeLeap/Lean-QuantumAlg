/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Stored

/-! # Native resource bounds for every stored phase path -/

namespace QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {allowAllocation : Bool} {width : Nat}
  (result : CInputRef ctx (.fixedVector width (.finite 2)))
  (correction : Fin width → UnitaryCircuit gates oracles ctx.quantumLayout)

private lemma atom_pool_le
    (bound : ResourcePool (.quantum gates oracles operations services))
    (index : Fin width) (value : Fin 2)
    (bounded : (correction index).eventCost operations services ≤ bound) :
    ResourcePool.ofList ((atValue correction index value).eventTrace operations services) ≤
      bound := by
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost (atValue correction index value)
    operations services]
  by_cases active : value.val = 1
  · simpa only [atValue, active, ite_true] using bounded
  · simp only [atValue, active, ite_false]
    change 0 ≤ bound
    exact zero_le

private lemma nativeOnPath_pool_le
    (bound : ResourcePool (.quantum gates oracles operations services))
    (bounded : ∀ index, (correction index).eventCost operations services ≤ bound)
    (positions : List (Fin width))
    (path : (code (operations := operations) (services := services) (allowAllocation :=
      allowAllocation) result correction positions).Path) :
    ResourcePool.ofList ((nativeOnPath result correction positions path).eventTrace
      operations services) ≤ positions.length • bound := by
  induction positions with
  | nil =>
      change 0 ≤ _
      exact zero_le
  | cons index rest ih =>
      let selected := atValue correction index (Circuit.finiteSelectedValue
        (.vectorGet result index) (atValue correction index) path.1)
      let following := nativeOnPath result correction rest path.2
      change ResourcePool.ofList
        (selected.eventTrace operations services ++ following.eventTrace operations services) ≤ _
      rw [ResourcePool.ofList_append, List.length_cons, succ_nsmul,
        add_comm (rest.length • bound) bound]
      exact add_le_add (atom_pool_le correction bound index _ (bounded index)) (ih path.2)

/-- Every syntactic path pays at most one of the available native corrections per position. -/
lemma code_resourcePool_le
    (bound : ResourcePool (.quantum gates oracles operations services))
    (bounded : ∀ index, (correction index).eventCost operations services ≤ bound)
    (positions : List (Fin width))
    (path : (code (operations := operations) (services := services) (allowAllocation :=
      allowAllocation) result correction positions).Path) :
    (code result correction positions).resourcePool path ≤ positions.length • bound := by
  rw [Circuit.resourcePool, (events_of_path result correction positions path).1]
  exact nativeOnPath_pool_le result correction bound bounded positions path

/-- All fixed retained-read steps and the terminal identity visit the same context. -/
lemma code_visitedContexts (positions : List (Fin width))
    (path : (code (operations := operations) (services := services)
      (allowAllocation := allowAllocation) result correction positions).Path) :
    (code result correction positions).visitedContexts path =
      List.replicate (positions.length + 1) ctx := by
  induction positions with
  | nil => rfl
  | cons index rest ih =>
      have first :
          (position result correction index).visitedContexts path.1 = [ctx] :=
        Circuit.finiteSelectedUnitary_visitedContexts (.vectorGet result index)
          (atValue correction index) path.1
      change (position result correction index).visitedContexts path.1 ++
        (code result correction rest).visitedContexts path.2 = _
      rw [first, ih path.2]
      rfl

end

end QuantumAlg.EncodedBit.Word.PhaseCorrection.Stored
