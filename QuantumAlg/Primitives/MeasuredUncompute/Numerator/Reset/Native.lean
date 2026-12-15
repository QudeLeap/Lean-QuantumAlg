/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Measurement
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Role.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Resources
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Resources
import all QuantumAlg.Core.Base.Depth.Transform
import all QuantumAlg.Core.Execution.Trace

/-! # Fixed correction on the original retained numerator outcomes -/

namespace QuantumAlg.MeasuredUncompute.NumeratorReset.Native

open Execution Gate.ClassicalMask NumeratorMeasurement

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private lemma wire_injective (width : Nat) : Function.Injective (wire width) := by
  intro left right same
  have physical := congrArg (fun position =>
    ((context width).quantumLayout.wire position).identity) same
  rw [wire_record, wire_record] at physical
  have reversed : left.rev = right.rev := Fin.ext (Nat.add_left_cancel physical)
  simpa only [Fin.rev_rev] using congrArg Fin.rev reversed

/-- Native layer order follows the physical suffix, opposite the little-endian stored word. -/
def wires (width : Nat) : Fin width ↪ Fin (context width).systemCount :=
  ⟨fun index => wire width index.rev,
    (wire_injective width).comp (Fin.revPerm (n := width)).injective⟩

def outcomes (width : Nat) (index : Fin width) :
    CWriteRef (context width) (.finite 2) :=
  cell width index.rev

private lemma qubits (width : Nat) (index : Fin width) :
    ((context width).quantumLayout.wire (wires width index)).dimension = 2 :=
  wire_dimension width index.rev

private lemma distinct (width : Nat) :
    Function.Injective (fun index => (outcomes width index).key) :=
  (cells_distinct width).comp (Fin.revPerm (n := width)).injective

private abbrev role (width : Nat) (allowAllocation : Bool) :
    Circuit (.quantum AlgorithmGate.model .empty) (context width) (context width) allowAllocation :=
  roleCorrection (wires width) (qubits width) (outcomes width) (distinct width)
    .empty .empty .empty

/-- Each original retained scalar selects its own fixed X or identity in one parallel layer. -/
def code : ∀ (width : Nat) (allowAllocation : Bool),
    Circuit (.quantum AlgorithmGate.model .empty) (context width) (context width) allowAllocation
  | 0, _ => .id _
  | width + 1, allowAllocation => role (width + 1) allowAllocation

/-- The empty numerator is the literal identity in the unchanged full frame. -/
lemma code_zero (allowAllocation : Bool) : code 0 allowAllocation = .id _ := rfl

private lemma selector_unitDepth {ctx : RuntimeCtx .quantum} (input : Selector ctx)
    (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (services : ClassicalOracleModel)
    (path : (input.code wire qubit .empty .empty services).Path) :
    (input.code wire qubit .empty .empty services).depth (fun _ => 1) path ≤ 1 := by
  cases input with
  | bit operand =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1
  | outcome operand =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1

private lemma tree_unitDepth {ctx : RuntimeCtx .quantum} (tree : Tree ctx) :
    ∀ (services : ClassicalOracleModel) (path : (tree.code .empty .empty services).Path),
      (tree.code .empty .empty services).depth (fun _ => 1) path ≤ 1 := by
  induction tree with
  | empty ctx => intros; exact Nat.zero_le 1
  | leaf input wire qubit => exact selector_unitDepth input wire qubit
  | @pair left right separate first second firstBound secondBound =>
      intro services path
      let leftCode := first.code .empty .empty services
      let rightCode := second.code .empty .empty .empty
      change DepthExpr.depthEval (fun _ => 1)
        ((Circuit.parallelQuantum (.rightEmpty services) separate leftCode rightCode).eventDepth
          path) ≤ 1
      rw [Circuit.eventDepth]
      simp only [DepthExpr.depthEval, DepthExpr.depthEval_mapSchedule, Bool.false_eq_true,
        ite_false, Function.comp_def]
      exact Nat.max_le.mpr ⟨firstBound services path.1, secondBound .empty path.2⟩

/-- Under unit durations the actual correction is one layer, or zero for an empty word. -/
lemma code_unitDepth (width : Nat) (allowAllocation : Bool)
    (path : (code width allowAllocation).Path) :
    (code width allowAllocation).depth (fun _ => 1) path ≤ if width = 0 then 0 else 1 := by
  cases width with
  | zero => exact Nat.le_refl 0
  | succ width =>
      change ((roleTree (wires (width + 1)) (qubits (width + 1)) (outcomes (width + 1))
        (distinct (width + 1))).code .empty .empty .empty).depth (fun _ => 1) path ≤ 1
      exact tree_unitDepth _ .empty path

/-- Count the charged X coordinates of the actual fixed path. -/
def selectedCount : ∀ width allowAllocation, (code width allowAllocation).Path → Nat
  | 0, _, _ => 0
  | width + 1, _, path =>
      (roleTree (wires (width + 1)) (qubits (width + 1)) (outcomes (width + 1))
        (distinct (width + 1))).xCount .empty .empty .empty path

/-- The trace charges the precise number of selected X gates and nothing else. -/
lemma code_cost (width : Nat) (allowAllocation : Bool)
    (path : (code width allowAllocation).Path) :
    (code width allowAllocation).resourcePool path = selectedCount width allowAllocation path •
      ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) := by
  cases width with
  | zero => rfl
  | succ width => exact Tree.code_resourcePool .empty .empty _ .empty path

/-- Every possible fixed path charges at most one native X on each numerator wire. -/
lemma code_pool (width : Nat) (allowAllocation : Bool)
    (path : (code width allowAllocation).Path) :
    ∃ chosen ≤ width, (code width allowAllocation).resourcePool path =
      chosen • ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) := by
  cases width with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ width =>
      exact roleCorrection_resourcePool (wires (width + 1)) (qubits (width + 1))
        (outcomes (width + 1)) (distinct (width + 1)) .empty .empty .empty path

/-- Correction neither allocates nor reclassifies any live input, result cell or EEA role. -/
lemma code_visited (width : Nat) (allowAllocation : Bool)
    (path : (code width allowAllocation).Path) :
    (code width allowAllocation).visitedContexts path = [context width] := by
  cases width <;> rfl

end

end QuantumAlg.MeasuredUncompute.NumeratorReset.Native
