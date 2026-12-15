/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.NativeCoordinates

/-! # Exact granted query on every path of the actual paid observation -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines

noncomputable section

private abbrev groupQuery (N : Nat) : Resource.Event (model N) := .oracle .groupOperation

private lemma setup_query_zero (N : Nat) :
    ResourcePool.count (groupQuery N) (setupEventBudget N) = 0 := by
  simp [setupEventBudget, setupPrefixEvents, Modular.NativePower.Runtime.eventEnvelope,
    Modular.NativePower.exponentEnvelope, Modular.NativePower.bitEnvelope,
    Modular.NativePower.multiplyEnvelope]

private lemma stagePools_query_count (N : Nat) (setup : ResourcePool (model N))
    (setupZero : ResourcePool.count (groupQuery N) setup = 0) :
    ResourcePool.count (groupQuery N)
      (((canonicalPrep N).eventCost BitWord.model .empty +
        (setup + ResourcePool.singleton (groupQuery N))) +
        (canonicalReadout N).eventCost BitWord.model .empty) = 1 := by
  have original := Retry.Finite.Cleanup.member_query N
  unfold memberEventBudget at original
  simp only [canonicalPrep, canonicalReadout, ResourcePool.count_add,
    ResourcePool.count_singleton_self, setupZero, Nat.zero_add,
    Retry.Finite.Cleanup.groupQuery, groupQuery] at original ⊢
  omega

private lemma paidStage_query_mem {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)
    (path : (paidStage wires modulus parameter cells).Path) :
    groupQuery N ∈ (paidStage wires modulus parameter cells).eventTrace path := by
  let setup := StoredTarget.setupForOracle (paidOracle N) modulus parameter cells
  let invoked := invoke wires (actualGenerator cells) (actualTarget cells)
  have queried := invoke_eventTrace wires (actualGenerator cells) (actualTarget cells) path.1.2.2
  change groupQuery N ∈ ((preparationWord wires).eventTrace BitWord.model .empty ++
    (setup.eventTrace path.1.2.1 ++ invoked.eventTrace path.1.2.2)) ++
      (readoutWord wires).eventTrace BitWord.model .empty
  rw [queried]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ List.mem_cons_self))

private lemma paidStage_query_count {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N)) (cells : StoredTarget.Cells ctx N)
    (path : (paidStage wires modulus parameter cells).Path) :
    ResourcePool.count (groupQuery N) ((paidStage wires modulus parameter cells).resourcePool
      path) = 1 := by
  have bounded := (paidStage_accounted wires modulus parameter cells (fun _ => 0) path).1
  have upper := (ResourcePool.le_iff_count.mp bounded) (groupQuery N)
  have allowance : ResourcePool.count (groupQuery N) (stageEventBudget N) = 1 :=
    stagePools_query_count N (setupEventBudget N) (setup_query_zero N)
  rw [allowance] at upper
  have lower : 0 < ResourcePool.count (groupQuery N)
      ((paidStage wires modulus parameter cells).resourcePool path) := by
    have present := paidStage_query_mem wires modulus parameter cells path
    rw [Circuit.resourcePool, ResourcePool.count_ofList]
    exact List.count_pos_iff.mpr present
  exact Nat.le_antisymm upper (Nat.succ_le_of_lt lower)

private lemma scopedStage_query_count {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : (layout N).wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef ctx (ParameterShape N))
    (path : (scopedStage wires modulus parameter).Path) :
    ResourcePool.count (groupQuery N) ((scopedStage wires modulus parameter).resourcePool path) =
      1 := by
  let law := fun {inner : RuntimeCtx .quantum} (_ : ClassicalWorkspace.Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires) (code : Circuit (model N) inner inner) =>
      ∀ actual : code.Path, ResourcePool.count (groupQuery N) (code.resourcePool actual) = 1
  have exactUsage := ClassicalWorkspace.withCellsWithQuantumWiresFrom_property (model := model N)
    (ClassicalWorkspace.Transport.id ctx) rfl (operandShapes N)
    (fun cells _ lift _ same _ => scopedBody wires modulus parameter cells lift same)
    law (fun _ _ _ _ _ _ innerUsage => innerUsage)
    (fun cells _ lift _ same _ =>
      paidStage_query_count (wires.trans
        (ClassicalWorkspace.quantumLayout_wires_of_quantumWires same))
        (lift.liftInput modulus) (lift.liftInput parameter) (targetCells cells))
  exact exactUsage path

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N))

/-- A paid observation performs exactly one query to the original declared group oracle. -/
lemma sampleBody_query_count (path : (sampleBody base noQuantum N modulus parameter).Path) :
    ResourcePool.count (groupQuery N)
      ((sampleBody base noQuantum N modulus parameter).resourcePool path) = 1 := by
  have queried := scopedStage_query_count (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    path.1
  rw [observation_pool_append, ResourcePool.count_add]
  change ResourcePool.count (groupQuery N) ((scopedStage _ _ _).resourcePool path.1) + _ = 1
  rw [queried]
  simp [terminalEvents]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
