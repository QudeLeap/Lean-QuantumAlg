/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Fixture
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Canonical
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operands

/-! # One real canonical run and two supplied orders at the same public geometry -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace RetryController

noncomputable section

private lemma fixtureFits : testGeometry.orderWidth + 1 ≤ testGeometry.phaseWidth := by decide

private abbrev fixtureStage := actualScope testGeometry TestGroup fixtureFits
private abbrev fixtureContext := (actualScopeFrame testGeometry TestGroup).1
private abbrev fixtureFrame := (actualScopeFrame testGeometry TestGroup).2

private def canonicalFixtureStore (problem : KnownOrderProblem TestGroup) : Store fixtureContext :=
  Store.ofValues fixtureContext (fun key _ shape _ => fixtureValue problem key shape)

private lemma fixture_read {shape : CShape} (problem : KnownOrderProblem TestGroup)
    (read : CInputRef fixtureContext shape) (borrowed : BorrowedRead read)
    (key : StorageKey) (physical : read.storageKeys = [key]) :
    (canonicalFixtureStore problem).read read = fixtureValue problem key shape := by
  obtain ⟨ref, rfl, _⟩ := borrowed
  change [ref.key] = [key] at physical
  have exactKey : ref.key = key := List.singleton_injective physical
  unfold canonicalFixtureStore
  exact (Store.read_ofValues (fun key _ shape _ => fixtureValue problem key shape) ref).trans
    (congrArg (fun key => fixtureValue problem key shape) exactKey)

universe u

private lemma scopedFixture_inputKeys (geometry : Geometry) (G : Type u)
    [Group G] [Fintype G] (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (controlShapes geometry ++
      retryShapes geometry)) (distinct : cells.Distinct)
    (move : Transport (resultContext geometry G) inner)
    (same : (resultContext geometry G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geometry G) inner) :
    let inputs := (scopedRoundsAt geometry G fits cells distinct move same extension).inputs
    inputs.order.storageKeys = [⟨0⟩] ∧ inputs.generator.storageKeys = [⟨1⟩] ∧
      inputs.target.storageKeys = [⟨2⟩] := by
  let carry := scopedReadoutCarry geometry G move
  let width := capacity geometry
  have keys {shape : CShape} (read : CInputRef (bankContext geometry G) shape) :
      (carry.liftInput (liftThroughReadouts geometry G width read)).storageKeys =
        read.storageKeys := by
    let lifted := MeasurementCells.liftInput 2 read (measurements geometry width)
    have retained := CInputRef.storageKeys_underRetained lifted (scratchKey geometry G width)
      (.finite 2) (scratchFresh geometry G width)
    exact (Transport.liftInput_storageKeys carry (liftThroughReadouts geometry G width read)).trans
      (retained.trans (MeasurementCells.liftInput_storageKeys 2 read (measurements geometry width)))
  exact ⟨keys (bankInputs geometry G).order, keys (bankInputs geometry G).generator,
    keys (bankInputs geometry G).target⟩

private lemma fixture_matches_canonical (problem : KnownOrderProblem TestGroup)
    (geometry : Geometry.ofProblem problem = testGeometry) (small : problem.order < 16) :
    fixtureStage.inputs.Matches (canonicalFixtureStore problem) problem := by
  obtain ⟨order, generator, target⟩ := scopedInputs_borrowed testGeometry TestGroup fixtureFits
    fixtureFrame.cells fixtureFrame.distinct fixtureFrame.transport fixtureFrame.same
    fixtureFrame.extension
  obtain ⟨orderKey, generatorKey, targetKey⟩ :=
    scopedFixture_inputKeys testGeometry TestGroup fixtureFits fixtureFrame.cells
      fixtureFrame.distinct fixtureFrame.transport fixtureFrame.same fixtureFrame.extension
  refine ⟨geometry, ?_, ?_, ?_⟩
  · have observed := fixture_read problem fixtureStage.inputs.order order ⟨0⟩ orderKey
    refine (congrArg CShape.Value.toNat observed).trans ?_
    change (CShape.wordOfNat 4 (if (⟨0⟩ : StorageKey) = ⟨0⟩ then problem.order else 0)).toNat = _
    rw [ite_eq_left rfl]
    exact Nat.mod_eq_of_lt small
  · exact (fixture_read problem fixtureStage.inputs.generator generator ⟨1⟩ generatorKey).trans
      (by simp [fixtureValue])
  · have apart : (⟨2⟩ : StorageKey) ≠ ⟨1⟩ := by decide
    exact (fixture_read problem fixtureStage.inputs.target target ⟨2⟩ targetKey).trans
      (by simp [fixtureValue, apart])

/-- The count cell used by this actual circuit reads 6000 and 1469 for the two supplied orders. -/
lemma canonical_count_six_seven :
    let controller := RetryController.intoRecord (model := testGeometry.model TestGroup)
      fixtureStage.inputs.order fixtureStage.retry
    let hidden := ClassicalFiniteGroupOracle.encode TestGroup 1
    ((controller (canonicalFixtureStore six, hidden)).1.1.read fixtureStage.reads.count).toNat =
      6000 ∧
    ((controller (canonicalFixtureStore seven, hidden)).1.1.read fixtureStage.reads.count).toNat =
      1469 := by
  have exactCount := scopedRoundsAt_count_ref testGeometry TestGroup fixtureFits fixtureFrame.cells
    fixtureFrame.distinct fixtureFrame.transport fixtureFrame.same fixtureFrame.extension
  have distinct := scopedRoundsAt_retry_distinct testGeometry TestGroup fixtureFits
    fixtureFrame.cells fixtureFrame.distinct fixtureFrame.transport fixtureFrame.same
    fixtureFrame.extension
  dsimp only
  change fixtureStage.reads.count = _ at exactCount
  rw [exactCount]
  exact paidCount_same_capacity_six_seven fixtureStage.inputs six seven rfl rfl fixtureStage.retry
    (canonicalFixtureStore six) (canonicalFixtureStore seven)
    (fixture_matches_canonical six geometry_six_seven.1 (by decide))
    (fixture_matches_canonical seven geometry_six_seven.2 (by decide))
    (ClassicalFiniteGroupOracle.encode TestGroup 1) distinct

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
