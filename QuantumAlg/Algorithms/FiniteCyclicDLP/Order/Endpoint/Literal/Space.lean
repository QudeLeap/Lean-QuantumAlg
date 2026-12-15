/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Time
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Space
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.Trivial.Native.Resources
import all QuantumAlg.Core.Base.Accounting.Context

/-! # Width and native group dimensions of the retained all-order sampler -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open ClassicalRoutines.FiniteCyclicDLP ClassicalRoutines.NumberTheory.Checked.SignedReduction
open scoped BigOperators

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

private lemma count_dimensions {count : Nat} (dimensions : Fin count → ℕ+) (query : ℕ+) :
    (List.ofFn dimensions).count query =
      ∑ index, if dimensions index = query then 1 else 0 := by
  induction count with
  | zero => simp
  | succ count smaller =>
      simp only [List.ofFn_succ, List.count_cons, beq_iff_eq, Fin.sum_univ_succ]
      rw [smaller, Nat.add_comm]

private lemma layout_dimensionCount (P : KnownOrderProblem G) (count : Nat) (query : ℕ+) :
    (OrderBatch.layout P count).dimensionCount query =
      count * ((OrderOracle.layout P).dimensionCount query) := by
  simp only [QuantumLayout.dimensionCount, QuantumLayout.dimensions, count_dimensions]
  let bank := fun index : Fin (OrderBatch.bankSize P) =>
    if ((OrderOracle.layout P).wire index).dimension = query then 1 else 0
  change (∑ index : Fin (count * OrderBatch.bankSize P),
    bank (finProdFinEquiv.symm index).2) = count * (∑ index, bank index)
  calc
    _ = ∑ pair : Fin count × Fin (OrderBatch.bankSize P), bank pair.2 :=
      Fintype.sum_equiv finProdFinEquiv.symm _ _ (by intro index; rfl)
    _ = _ := by simp [Fintype.sum_prod_type]

/-- Count every exponent and native group system, including coincident dimensions. -/
lemma orderBatch_dimensionCount (P : KnownOrderProblem G) (count : Nat) (query : ℕ+) :
    (OrderBatch.layout P count).dimensionCount query =
      (if 2 = query then count * (OrderPreparation.width P + OrderPreparation.width P) else 0) +
      (if OrderOracle.workspaceDimension G = query then count else 0) := by
  have workspace : (OrderOracle.workspaceLayout P).dimensionCount query =
      if OrderOracle.workspaceDimension G = query then 1 else 0 :=
    QuantumLayout.dimensionCount_uniform 1 (OrderOracle.workspaceDimension G) query
      (fun _ => OrderPreparation.width P + OrderPreparation.width P)
      (fun _ _ _ => Subsingleton.elim _ _)
  rw [layout_dimensionCount, OrderOracle.layout, QuantumLayout.dimensionCount_append, workspace]
  have exponent :
      (OrderOracle.exponentLayout P).dimensionCount query =
        if 2 = query then OrderPreparation.width P + OrderPreparation.width P else 0 :=
    QuantumLayout.dimensionCount_uniform _ 2 query Fin.val Fin.val_injective
  rw [exponent]
  by_cases bit : (2 : ℕ+) = query <;>
    by_cases group : OrderOracle.workspaceDimension G = query <;>
    simp [bit, group, Nat.mul_add]

private lemma scratch_eq (P : KnownOrderProblem G) :
    recoveryScratchBudget P =
      SpacePool.ofShape (.bits (27 * OrderPreparation.width P +
        9 * signedWidth (OrderPreparation.width P) + 24)) := by
  rw [recoveryScratchBudget, OrderRecovery.Native.recoveryScratchSpace,
    OrderRecovery.Native.selectionAttemptSpace, OrderRecovery.Native.attemptActiveSpace,
    RawRecovery.Native.singleExposureActiveSpace_eq_shape]
  ext axis
  cases axis with
  | classicalBits =>
      simp [Trivial.Native.zeroActiveSpace, Trivial.Native.zeroShapes,
        OrderRecovery.Native.selectorShapes, OrderRecovery.Native.attemptShapes,
        RawRecovery.Native.preparationShapes, RawRecovery.Native.scaleDivisionShape,
        SpacePool.ofShape, SpacePool.max, CShape.bitWidth, Nat.max]
      omega
  | quantumSystems dimension =>
      simp [Trivial.Native.zeroActiveSpace, Trivial.Native.zeroShapes,
        OrderRecovery.Native.selectorShapes, OrderRecovery.Native.attemptShapes,
        RawRecovery.Native.preparationShapes, RawRecovery.Native.scaleDivisionShape,
        SpacePool.ofShape, SpacePool.max]

/-- Count retained sample bits and the live arithmetic workspace. -/
macro "orderedDLPClassicalBits% " width:term:max repeats:term:max : term =>
  `(let wide : Nat := $width + 1
    let signed := wide * (2 * wide + 1) + 3
    $repeats * ($width + $width) + 28 * $width + 9 * signed + 25)

/-- Separate the two-level systems, group registers and classical storage. -/
macro "orderedDLPSpaceCounts% " width:term:max repeats:term:max
    groupDimension:term:max : term =>
  `(SpacePool.ofCounts
      [(.quantumSystems 2, $repeats * ($width + $width)),
        (.quantumSystems $groupDimension, $repeats),
        (.classicalBits, orderedDLPClassicalBits% $width $repeats)])

/-- Exponent and group systems contribute to their actual dimension coordinates. -/
macro "orderedDLPSpace% " order:term:max groupDimension:term:max : term =>
  `(let width := Nat.clog 2 (12 * $order)
    let repeats := orderedDLPRepeat% $order
    orderedDLPSpaceCounts% width repeats $groupDimension)

private lemma residentBudget_le_literal (P : KnownOrderProblem G) :
    residentBudget P ≤ orderedDLPSpace% (P.order) (OrderOracle.workspaceDimension G) := by
  have width_eq : Nat.clog 2 (12 * P.order) = OrderPreparation.width P := rfl
  have coefficient :
      signedWidth (OrderPreparation.width P) ≤
        (OrderPreparation.width P + 1) * (2 * (OrderPreparation.width P + 1) + 1) + 3 :=
    ClassicalAlgorithms.NumberTheory.XGCD.executionCoefficientWidth_le_quadratic
      (OrderPreparation.width P + 1)
  have bit : Nat.clog 2 2 = 1 := by decide
  rw [orderedDLPRepeat_eq P, residentBudget, scratch_eq, outputContext,
    RuntimeCtx.residentSpace_addRetained, OrderBatch.post_residentSpace]
  apply SpacePool.le_iff_count.mpr
  intro axis
  cases axis with
  | classicalBits =>
      simp [SpacePool.count, SpacePool.ofCounts, SpacePool.ofShape, SpacePool.ofQuantumLayout,
        CShape.bitWidth, OrderExecution.sampleWidth, bit, width_eq]
      omega
  | quantumSystems dimension =>
      rw [SpacePool.count_add, SpacePool.count_add, SpacePool.count_add,
        SpacePool.count_quantumSystems_ofQuantumLayout, orderBatch_dimensionCount]
      simp [SpacePool.count, SpacePool.ofCounts, SpacePool.ofShape, eq_comm, width_eq]

private lemma auxiliaryBudget_eq_resident (P : KnownOrderProblem G) :
    auxiliaryBudget P = residentBudget P := by
  rw [auxiliaryBudget, residentBudget, outputContext, RuntimeCtx.auxiliarySpace_addRetained,
    RuntimeCtx.residentSpace_addRetained, OrderBatch.post_auxiliarySpace,
    OrderBatch.post_residentSpace]

/-- The complete actual paths fit the literal physical and classical dimension counts. -/
lemma code_space_le_literal (P : KnownOrderProblem G) (path : (code P).Path) :
    (code P).peakResidentSpace path ≤
      orderedDLPSpace% (P.order) (OrderOracle.workspaceDimension G) ∧
      (code P).peakAuxiliarySpace path ≤
        orderedDLPSpace% (P.order) (OrderOracle.workspaceDimension G) := by
  have bounded := residentBudget_le_literal P
  exact ⟨(code_resident_le P path).trans bounded,
    (code_auxiliary_le P path).trans ((auxiliaryBudget_eq_resident P).le.trans bounded)⟩

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
