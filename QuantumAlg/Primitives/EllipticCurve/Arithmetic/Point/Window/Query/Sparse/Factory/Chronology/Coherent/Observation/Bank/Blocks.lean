/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.DeterministicHead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ScopeBlocks
import all QuantumAlg.Util.Logic.Ite

/-! # Complete measured Point branches retain the exact entrance and both lexical releases -/

namespace QuantumAlg.Execution

open ClassicalWorkspace.AllocationSource
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

private lemma retained_head_bank_blocks
    {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} (scope : Outer = Inner)
    (original : ExecutionState Original Outer) (prepared : ExecutionState Prepared Inner)
    (measured : ExecutionState Measured Inner) (returned : ExecutionState Returned Outer)
    (prepare : Original → Prepared) (measure : Prepared → Outcome → Measured)
    (release : Measured → Returned)
    (head : UnitaryOperator Inner) (point : Prepared → Outcome → HilbertOperator Inner)
    {headDecision : DecidableEq Prepared} {pointDecision : DecidableEq Measured}
    {endDecision : DecidableEq Returned}
    (entrance : prepared = @ExecutionState.mapClassical Original Prepared _ _ Inner headDecision
      ((castScopeRegister scope original).applyUnitary (fun _ => head)) prepare)
    (pointBlocks : ∀ result, (measured.block result).matrix = ∑ prior, ∑ outcome,
      @ite (HilbertOperator Inner) (measure prior outcome = result) (pointDecision _ _)
        (point prior outcome * (prepared.block prior).matrix *
          (point prior outcome).conjTranspose) 0)
    (exit : returned = @ExecutionState.mapClassical Measured Returned _ _ Outer endDecision
      (castScopeRegister scope.symm measured) release) (result : Returned) :
    (returned.block result).matrix =
      ∑ entry, ∑ outcome, @ite (HilbertOperator Outer)
        (release (measure (prepare entry) outcome) = result) (endDecision _ _)
        (let op := cast (congrArg HilbertOperator scope.symm)
          (point (prepare entry) outcome * (head : HilbertOperator Inner))
         op * (original.block entry).matrix * op.conjTranspose) 0 := by
  cases scope
  let recorded entry outcome := measure (prepare entry) outcome
  let op entry outcome := point (prepare entry) outcome * (head : HilbertOperator Outer)
  have first result : (measured.block result).matrix = ∑ prior, ∑ outcome,
      @ite (HilbertOperator Outer) (measure prior outcome = result)
        (Classical.decEq Measured _ _)
        (point prior outcome * (prepared.block prior).matrix *
          (point prior outcome).conjTranspose) 0 := by
    refine (pointBlocks result).trans ?_
    apply Finset.sum_congr rfl
    intro prior _
    apply Finset.sum_congr rfl
    intro outcome _
    exact ite_decisions_irrel _ _ _ _
  have joint := deterministic_head_then_recorded original prepared measured prepare measure head
    point entrance first
  exact @scope_recorded_matrix Original Outcome Measured Returned _ _ _ _
    (Classical.decEq Measured) endDecision Outer Outer rfl measured returned release recorded
    (fun entry outcome => op entry outcome * (original.block entry).matrix *
      (op entry outcome).conjTranspose) joint exit result

private def bank_blocks_from_records
    {Original Prepared Measured Returned Outcome : Type}
    [Fintype Original] [Fintype Prepared] [Fintype Measured] [Fintype Returned] [Fintype Outcome]
    {Outer Inner : Register} {scope : Outer = Inner}
    {original : ExecutionState Original Outer} {prepared : ExecutionState Prepared Inner}
    {measured : ExecutionState Measured Inner} {returned : ExecutionState Returned Outer}
    {prepare : Original → Prepared} {measure : Prepared → Outcome → Measured}
    {release : Measured → Returned}
    {head : UnitaryOperator Inner} {point : Prepared → Outcome → HilbertOperator Inner}
    {headDecision : DecidableEq Prepared} {pointDecision : DecidableEq Measured}
    {endDecision : DecidableEq Returned}
    (entrance : prepared = @ExecutionState.mapClassical Original Prepared _ _ Inner headDecision
      ((castScopeRegister scope original).applyUnitary (fun _ => head)) prepare)
    (pointBlocks : ∀ result, (measured.block result).matrix = ∑ prior, ∑ outcome,
      @ite (HilbertOperator Inner) (measure prior outcome = result) (pointDecision _ _)
        (point prior outcome * (prepared.block prior).matrix *
          (point prior outcome).conjTranspose) 0)
    (exit : returned = @ExecutionState.mapClassical Measured Returned _ _ Outer endDecision
      (castScopeRegister scope.symm measured) release) :=
  PLift.up (retained_head_bank_blocks scope original prepared measured returned
    prepare measure release head point entrance pointBlocks exit)

end

end QuantumAlg.Execution
