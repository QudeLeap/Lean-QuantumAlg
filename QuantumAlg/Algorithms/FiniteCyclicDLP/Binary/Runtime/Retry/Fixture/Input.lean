/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Fixture.Canonical
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint

/-! # The actual caller stores used by the same public-geometry fixture -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private def fixtureCallerStore (source : KnownOrderProblem TestGroup) : Store base :=
  Store.ofValues base (fun key _ shape _ => fixtureValue source key shape)

private lemma fixtureCallerMatches (source : KnownOrderProblem TestGroup)
    (same : Geometry.ofProblem source = testGeometry) (small : source.order < 16) :
    (inputRefs testGeometry TestGroup).Matches (fixtureCallerStore source) source := by
  have load {shape : CShape} (read : CStorageRef base shape) :
      (fixtureCallerStore source).read (.storage read) = fixtureValue source read.key shape :=
    Store.read_ofValues (fun key _ shape _ => fixtureValue source key shape) read
  refine ⟨same, ?_, ?_, ?_⟩
  · change ((fixtureCallerStore source).read (.storage _)).toNat = _
    refine (congrArg CShape.Value.toNat (load _)).trans ?_
    change (CShape.wordOfNat 4 (if (⟨0⟩ : StorageKey) = ⟨0⟩ then source.order else 0)).toNat = _
    rw [ite_eq_left rfl]
    exact Nat.mod_eq_of_lt small
  · change (fixtureCallerStore source).read (.storage _) = _
    refine (load _).trans ?_
    change fixtureValue source ⟨1⟩ (.finite (ClassicalFiniteGroupOracle.cardinality TestGroup)) = _
    simp [fixtureValue]
  · change (fixtureCallerStore source).read (.storage _) = _
    refine (load _).trans ?_
    change fixtureValue source ⟨2⟩ (.finite (ClassicalFiniteGroupOracle.cardinality TestGroup)) = _
    have apart : (⟨2⟩ : StorageKey) ≠ ⟨1⟩ := by decide
    simp [fixtureValue, apart]

private abbrev fixtureRun := run testGeometry TestGroup fixtureFits
private abbrev fixtureModel := testGeometry.model TestGroup
private abbrev fixtureReference := (RuntimeCtx.empty : RuntimeCtx .quantum).register

private def fixtureVector : NormalizedVector (base.register.prod fixtureReference) :=
  NormalizedVector.ket (base.quantumLayout.zeroLabel,
    (RuntimeCtx.empty : RuntimeCtx .quantum).quantumLayout.zeroLabel)

private abbrev FixtureEntry := Store base × fixtureModel.classicalOracles.HiddenState

private def fixtureEntryEq : DecidableEq FixtureEntry := Classical.decEq FixtureEntry

private def fixtureOracleInput (source : KnownOrderProblem TestGroup) :
    OracleInput fixtureModel.classicalOracles base fixtureReference := by
  let entry : FixtureEntry := (fixtureCallerStore source,
    ClassicalFiniteGroupOracle.encode TestGroup 1)
  let pure := DensityOperator.ofPure fixtureVector
  refine ⟨@ExecutionState.ofValue FixtureEntry _ _ fixtureEntryEq entry pure, ?_⟩
  exact (@ExecutionState.ofValue_mass FixtureEntry _ _ fixtureEntryEq entry pure).trans
    (DensityOperator.ofPure_normalized fixtureVector)

private lemma supported_ofValue_eq {Entries : Type} [Fintype Entries] {R : Register}
    (decideSame : DecidableEq Entries) (entry row : Entries) (density : DensityOperator R)
    (live : 0 < ((@ExecutionState.ofValue Entries _ R decideSame entry density).block row).mass) :
    row = entry := by
  by_contra different
  have zero : (@ExecutionState.ofValue Entries _ R decideSame entry density).block row =
      DensityOperator.zero R := by
    simp only [ExecutionState.ofValue_block, different, ite_false]
  rw [zero, DensityOperator.zero_mass] at live
  exact (lt_irrefl 0 live).elim

private lemma exactFixture_admitted (source : KnownOrderProblem TestGroup)
    (same : Geometry.ofProblem source = testGeometry) (small : source.order < 16) :
    InputAdmitted testGeometry source (sourceEnvironment testGeometry source same)
      (fixtureOracleInput source).caller.localState := by
  refine ⟨same, rfl, ?_⟩
  intro store live
  rw [Execution.Input.localState_block_mass] at live
  obtain ⟨entry, location, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff (fixtureOracleInput source).state
      Prod.fst store).mp live
  have exactEntry : entry =
      (fixtureCallerStore source, ClassicalFiniteGroupOracle.encode TestGroup 1) := by
    apply supported_ofValue_eq fixtureEntryEq _ entry (DensityOperator.ofPure fixtureVector)
    unfold fixtureOracleInput at supported
    exact supported
  have exactStore : store = fixtureCallerStore source :=
    location.symm.trans (congrArg Prod.fst exactEntry)
  exact exactStore.symm ▸ fixtureCallerMatches source same small

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
