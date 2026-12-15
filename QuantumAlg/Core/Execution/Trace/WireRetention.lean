/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Boundary
import all QuantumAlg.Core.Base.Accounting.Context

/-! # A native circuit retains every live physical wire in its final context -/

namespace QuantumAlg.Circuit

open Execution

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- Physical preparation may add wires and no actual constructor releases an existing wire. -/
lemma inputQuantumWires_sublist_output (code : Circuit model pre post allowAllocation) :
    List.Sublist pre.quantumWires post.quantumWires := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ
  | iterate | workspace | embed | quantumLayoutView | parallelClassical | parallelQuantum =>
      exact List.Sublist.refl _
  | retain ctx _ _ _ =>
      simpa only [RuntimeCtx.quantumWires_addRetained] using List.Sublist.refl ctx.quantumWires
  | prepareZero ctx key layout fresh separate =>
      rw [RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout]
      exact List.sublist_append_right _ _
  | seq _ _ first second => exact first.trans second
  | ifBit _ _ _ first _ | ifOutcome _ _ _ _ first _ => exact first

/-- Every actual visited physical layout is a sublist of the complete output wire list. -/
lemma visitedQuantumWires_sublist_output (code : Circuit model pre post allowAllocation)
    (path : code.Path) (visited : RuntimeCtx model.kind)
    (member : visited ∈ code.visitedContexts path) :
    List.Sublist visited.quantumWires post.quantumWires := by
  induction code with
  | id | classical | classicalQuery | unitary | operandGate | wordQuery | measureZ
  | embed | quantumLayoutView | parallelClassical | parallelQuantum =>
      simp only [visitedContexts, List.mem_singleton] at member
      subst visited
      exact List.Sublist.refl _
  | retain ctx key shape fresh =>
      simp only [visitedContexts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simpa only [RuntimeCtx.quantumWires_addRetained] using List.Sublist.refl _
      · exact List.Sublist.refl _
  | prepareZero ctx key layout fresh separate =>
      simp only [visitedContexts, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [RuntimeCtx.runtimeCtx_quantumWires_addOwnedLayout]
        exact List.sublist_append_right _ _
      · exact List.Sublist.refl _
  | seq first second firstIH secondIH =>
      rcases List.mem_append.mp member with left | right
      · exact (firstIH path.1 visited left).trans (inputQuantumWires_sublist_output second)
      · exact secondIH path.2 visited right
  | ifBit _ _ _ first second | ifOutcome _ _ _ _ first second =>
      cases path with
      | inl p => exact first p visited member
      | inr p => exact second p visited member
  | iterate count body ih =>
      simp only [visitedContexts, List.mem_cons, List.mem_flatten, List.mem_ofFn] at member
      rcases member with rfl | ⟨_, ⟨index, rfl⟩, member⟩
      · exact List.Sublist.refl _
      · exact ih (path index) visited member
  | workspace ctx key shape fresh body ih =>
      simp only [visitedContexts, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        at member
      rcases member with (rfl | inside) | rfl
      · exact List.Sublist.refl _
      · simpa only [RuntimeCtx.quantumWires_addWorkspace] using ih path visited inside
      · exact List.Sublist.refl _

/-- No earlier resident quantum coordinate can exceed the full actual output coordinate. -/
lemma peakResidentQuantum_eq_output {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum}
    (code : Circuit (.quantum gates oracles operations services) pre post allowAllocation)
    (path : code.Path) (dimension : ℕ+) :
    code.peakResidentSpace path (.quantumSystems dimension) =
      post.residentSpace (.quantumSystems dimension) := by
  let budget : SpacePool .quantum
    | .classicalBits => code.peakResidentSpace path .classicalBits
    | .quantumSystems d => post.residentSpace (.quantumSystems d)
  have bound := code.peakResidentSpace_le_of_visited path budget (by
    intro visited member coordinate
    cases coordinate with
    | classicalBits => exact code.residentSpace_le_peak_of_visited path visited member _
    | quantumSystems d =>
        rw [RuntimeCtx.residentSpace_quantumSystems]
        change _ ≤ post.residentSpace (.quantumSystems d)
        rw [RuntimeCtx.residentSpace_quantumSystems, RuntimeCtx.quantumLayout,
          RuntimeCtx.quantumLayout, dimensionCount_ofWires, dimensionCount_ofWires]
        exact ((code.visitedQuantumWires_sublist_output path visited member).map
          QuantumWire.dimension).count_le d)
  exact le_antisymm (bound _) (code.output_residentSpace_le_peak path _)

end QuantumAlg.Circuit
