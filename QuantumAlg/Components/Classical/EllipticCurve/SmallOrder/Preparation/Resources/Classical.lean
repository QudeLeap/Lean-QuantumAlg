/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources.Classical
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Resources
import Mathlib.Tactic.FinCases

/-! # Native event support of the actual small-order preparation prefix -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

noncomputable section

open Execution Field.Native.Shared
open OffsetPoint.Runtime (OnlyOperations operations_add operations_scale operations_sum
  operations_singleton offset_operations addition_operations multiply_operations
  subtract_operations coefficient_operations)
open ClassicalRoutines.Modular.Reduce.Native

variable {model : ExecutionModel} [BitWord.Selected model]

private lemma constant_operations (width : Nat) :
    OnlyOperations (ConstantWord.envelope model width) :=
  operations_scale width (operations_add (operations_singleton _) (operations_singleton _))

private lemma scan_operations (width capacity outputWidth : Nat) :
    OnlyOperations (Scan.Input.envelope model width capacity outputWidth) := by
  unfold Scan.Input.envelope Scan.envelope Scan.initializationEnvelope Scan.roundEnvelope
  refine operations_add (operations_singleton _) (operations_add
    (operations_add (constant_operations capacity) (operations_add (operations_singleton _) ?_))
    (operations_add (operations_scale _ (operations_add ?_ (operations_add
      (addition_operations width) (operations_singleton _)))) ?_))
  · simp [OnlyOperations, ResourcePool.ofList, Add.Native.infinityTrace]
  · simp [OnlyOperations, ResourcePool.ofList, PointEquality.coreEnvelope, PointEquality.coreTrace]
  · unfold Scan.Finish.envelope
    split_ifs
    · exact operations_singleton _
    · exact operations_add (operations_singleton _) (operations_singleton _)

private lemma cutoff_operations (width capacity : Nat) :
    OnlyOperations (Prefix.envelope model width capacity) := by
  unfold Prefix.envelope Cutoff.envelope
  exact operations_add
    (operations_add (constant_operations (capacity + 1))
      (operations_add (operations_singleton _) (operations_singleton _)))
    (scan_operations width capacity (capacity + 4))

open WindowTables.Outer.Preparation.Signed.Runtime

private lemma table_double_operations (width length : Nat) :
    OnlyOperations (doubleEnvelope model width length) := by
  unfold doubleEnvelope
  apply operations_sum
  intro index
  fin_cases index
  all_goals
    first
    | exact coefficient_operations width
    | exact multiply_operations width
    | exact subtract_operations width
    | exact operations_singleton _
    | simp [OnlyOperations, ResourcePool.ofList, doubleSlotEnvelope, addTrace,
      Field.Native.additionPrefixTrace,
        reductionEvents]

private lemma table_bases_operations (width length baseCount : Nat) :
    OnlyOperations (basesEnvelope model width length baseCount) :=
  operations_add (operations_scale 2 (operations_singleton _))
    (operations_scale baseCount (operations_scale 16 (table_double_operations width length)))

private lemma table_operations (width baseCount : Nat) :
    OnlyOperations (WindowTables.Outer.Preparation.Signed.Runtime.envelope model width baseCount) :=
  by
  unfold WindowTables.Outer.Preparation.Signed.Runtime.envelope scopeEnvelope pairedEnvelope
  refine operations_add ?_ (operations_add (operations_singleton _) (operations_add
    (operations_singleton _) (operations_add (subtract_operations width)
      (operations_add (table_bases_operations _ _ _) (table_bases_operations _ _ _)))))
  simp [OnlyOperations, ResourcePool.ofList, initializationEnvelope, ConstantWord.incrementEvent]

private lemma prepared_operations (width capacity baseCount : Nat) :
    OnlyOperations (SmallOrder.Preparation.envelope model width capacity baseCount) :=
  operations_add (cutoff_operations width capacity)
    (operations_add (offset_operations width capacity) (table_operations width baseCount))

variable {ctx : RuntimeCtx model.kind} {width capacity : Nat} (baseCount : Nat)
  (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))

/-- Nonclassical events have no count in either actual initial preparation arm. -/
lemma code_count_zero (event : Resource.Event model)
    (nonclassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (code (model := model) baseCount input).Path) :
    ResourcePool.count event ((code (model := model) baseCount input).resourcePool path) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro member
  obtain ⟨coordinate, equation⟩ := prepared_operations width capacity baseCount event
    (Multiset.mem_of_le (code_pool_le baseCount input path) member)
  exact nonclassical coordinate equation

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
