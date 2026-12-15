/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all Mathlib.Data.ZMod.Basic
import all Mathlib.Algebra.Group.TypeTags.Finite
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Workspace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source

/-! # Two concrete borrowed stores for one controller of geometry `(3, 7)` -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

private abbrev TestGroup := Multiplicative (ZMod 42)
private abbrev testGeometry : Geometry := ⟨3, 7⟩

private def source (order step : Nat) (positive : order ≠ 0)
    (exactOrder : order = 42 / Nat.gcd 42 step) : KnownOrderProblem TestGroup where
  generator := .ofAdd (step : ZMod 42)
  target := 1
  target_mem_zpowers := Subgroup.one_mem _
  order := order
  order_ne_zero := positive
  order_eq_orderOf := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by decide)]
    exact exactOrder

private abbrev six := source 6 7 (by decide) (by decide)
private abbrev seven := source 7 6 (by decide) (by decide)
private abbrev base := inputContext testGeometry TestGroup

private def allocation := AllocationSource.terminalFrameFrom (Transport.id base)
  rfl (frameShapes 3 7)

private abbrev ctx := allocation.1

private def testInputs : Inputs testGeometry TestGroup ctx :=
  let original := inputRefs testGeometry TestGroup
  let lift := allocation.2.transport
  ⟨lift.liftInput original.order, lift.liftInput original.generator, lift.liftInput original.target⟩

private def fixtureValue (problem : KnownOrderProblem TestGroup) (key : StorageKey)
    (shape : CShape) : CShape.Value shape :=
  match shape with
  | .unsignedWord width =>
    CShape.wordOfNat width (if key = ⟨0⟩ then problem.order else 0)
  | .finite size =>
    if same : ClassicalFiniteGroupOracle.cardinality TestGroup = size then
      CShape.Value.finite (same ▸ ClassicalFiniteGroupOracle.encode TestGroup
        (if key = ⟨1⟩ then problem.generator else problem.target))
    else CShape.initialValue (.finite size)
  | shape => CShape.initialValue shape

private def fixtureStore (problem : KnownOrderProblem TestGroup) : Store ctx :=
  Store.ofValues ctx (fun key _ shape _ => fixtureValue problem key shape)

private lemma read_fixtureValue (problem : KnownOrderProblem TestGroup) {shape : CShape}
    (ref : CStorageRef base shape) :
    (fixtureStore problem).read (.storage (allocation.2.transport.liftStorage ref)) =
      fixtureValue problem ref.key shape := by
  let lift := allocation.2.transport
  let lifted := lift.liftStorage ref
  exact (Store.read_ofValues (fun key _ shape _ => fixtureValue problem key shape) lifted).trans
    (congrArg (fun key => fixtureValue problem key shape) (lift.liftStorage_key ref))

private lemma generator_value (problem : KnownOrderProblem TestGroup) :
    (fixtureStore problem).read testInputs.generator =
      .finite (ClassicalFiniteGroupOracle.encode TestGroup problem.generator) := by
  change (fixtureStore problem).read (.storage (allocation.2.transport.liftStorage _)) = _
  refine (read_fixtureValue problem _).trans ?_
  change fixtureValue problem ⟨1⟩ (.finite (ClassicalFiniteGroupOracle.cardinality TestGroup)) = _
  simp [fixtureValue]

private lemma target_value (problem : KnownOrderProblem TestGroup) :
    (fixtureStore problem).read testInputs.target =
      .finite (ClassicalFiniteGroupOracle.encode TestGroup problem.target) := by
  change (fixtureStore problem).read (.storage (allocation.2.transport.liftStorage _)) = _
  refine (read_fixtureValue problem _).trans ?_
  change fixtureValue problem ⟨2⟩ (.finite (ClassicalFiniteGroupOracle.cardinality TestGroup)) = _
  have different : (⟨2⟩ : StorageKey) ≠ ⟨1⟩ := by decide
  simp [fixtureValue, different]

private lemma fixtureMatches (problem : KnownOrderProblem TestGroup)
    (geometry : Geometry.ofProblem problem = testGeometry) (small : problem.order < 16) :
    testInputs.Matches (fixtureStore problem) problem where
  geometry_eq := geometry
  order_eq := by
    change ((fixtureStore problem).read (.storage (allocation.2.transport.liftStorage _))).toNat = _
    refine (congrArg CShape.Value.toNat (read_fixtureValue problem _)).trans ?_
    change (CShape.wordOfNat 4 (if (⟨0⟩ : StorageKey) = ⟨0⟩ then problem.order else 0)).toNat = _
    rw [ite_eq_left rfl]
    exact Nat.mod_eq_of_lt small
  generator_eq := generator_value problem
  target_eq := target_value problem

/-- The ordinary typed caller stores for orders 6 and 7 share a group, code, and allocation. -/
lemma concrete_paid_count_readback :
    let retry := frameOfCells allocation.2.cells
    let hidden := ClassicalFiniteGroupOracle.encode TestGroup 1
    let program := RetryController.intoRecord (model := testGeometry.model TestGroup)
      testInputs.order retry
    ((program (fixtureStore six, hidden)).1.1.read (.storage retry.count.toCStorageRef)).toNat =
      6000 ∧
    ((program (fixtureStore seven, hidden)).1.1.read (.storage retry.count.toCStorageRef)).toNat =
      1469 := by
  exact paidCount_same_capacity_six_seven testInputs six seven rfl rfl
    (frameOfCells allocation.2.cells) (fixtureStore six) (fixtureStore seven)
    (fixtureMatches six geometry_six_seven.1 (by decide))
    (fixtureMatches seven geometry_six_seven.2 (by decide))
    (ClassicalFiniteGroupOracle.encode TestGroup 1)
    (frameOfCells_distinct allocation.2.cells allocation.2.distinct)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
