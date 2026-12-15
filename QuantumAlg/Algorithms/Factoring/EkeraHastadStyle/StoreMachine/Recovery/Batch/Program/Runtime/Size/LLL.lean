/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.NearestPlane
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.LLL.FixedFuel.Reset.Run

/-! # Fixed-fuel LLL counts both stored phase arms and the loop body once -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines.NumberTheory.SignedWord

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

private lemma firstSelection_size (refs : LatticeFirstPairMachine.Refs ctx width) :
    (LatticeFirstPairMachine.selectInto (model := model) refs).size = 19 := by
  rw [LatticeFirstPairMachine.selectInto, Circuit.circuit_ifBit_size]
  rfl

private lemma firstLovasz_size (refs : LatticeFirstPairMachine.Refs ctx width) :
    (LatticeFirstPairMachine.lovaszBranchInto (model := model) refs).size = 25 := by
  have compared : (LatticeLovasz.firstLovaszInto (model := model) refs.metric refs.lovasz).size =
    5 := rfl
  rw [LatticeFirstPairMachine.lovaszBranchInto, Circuit.circuit_seq_size,
    compared, firstSelection_size]

private lemma firstPair_size (refs : LatticeFirstPairMachine.Refs ctx width) :
    (LatticeFirstPairMachine.firstPairInto (model := model) refs).size = 79 := by
  have refreshed : (LatticeFirstPairMachine.reduceRefreshInto (model := model) refs).size =
    21 := rfl
  simp only [LatticeFirstPairMachine.firstPairInto, LatticeFirstPairMachine.reductionPrefixInto,
    Circuit.circuit_seq_size, rounded_division_size, refreshed, firstLovasz_size]

private lemma secondReduction_size (refs : LatticeSecondPairMachine.Refs ctx width) :
    (LatticeSecondPairMachine.secondPairPrefixInto (model := model) refs).size = 75 := by
  have refreshed : (LatticeSecondPairMachine.refreshInputsInto (model := model) refs).size =
    31 := rfl
  have reduced : (LatticeArithmetic.pointReduce (model := model)
    (writeInput refs.division32.output) refs.basis.second refs.basis.third
    refs.reduceProduct).size = 11 := rfl
  simp only [LatticeSecondPairMachine.secondPairPrefixInto, Circuit.circuit_seq_size,
    LatticeSecondPairMachine.divisionReductionInto, refreshed, rounded_division_size, reduced]

private lemma postReduction_size (refs : LatticeSecondPairPostReduction.Refs ctx width) :
    (LatticeSecondPairPostReduction.postReductionInto (model := model) refs).size = 53 := by
  have refreshed : (LatticeDotRefresh.refreshInto (model := model)
    refs.machine.basis.third refs.machine.basis.first
    (LatticeSecondPairPostReduction.refreshG31Refs refs)).size = 9 := rfl
  have reduced : (LatticeArithmetic.pointReduce (model := model)
    (writeInput refs.machine.division31.output) refs.machine.basis.first refs.machine.basis.third
    refs.machine.reduceProduct).size = 11 := rfl
  simp only [LatticeSecondPairPostReduction.postReductionInto, Circuit.circuit_seq_size,
    LatticeSecondPairPostReduction.divisionReductionInto, refreshed, rounded_division_size,
    reduced]

private lemma secondSelection_size (refs : LatticeSecondLovaszBranch.Refs ctx width) :
    (LatticeSecondLovaszBranch.selectInto (model := model) refs).size = 19 := by
  rw [LatticeSecondLovaszBranch.selectInto, Circuit.circuit_ifBit_size]
  rfl

private lemma secondLovasz_size (refs : LatticeSecondLovaszBranch.Refs ctx width) :
    (LatticeSecondLovaszBranch.branchInto (model := model) refs).size = 25 := by
  have compared : (LatticeLovasz.secondLovaszInto (model := model) refs.lovasz).size = 5 := rfl
  rw [LatticeSecondLovaszBranch.branchInto, Circuit.circuit_seq_size,
    compared, secondSelection_size]

private lemma secondPair_size (refs : LatticeSecondPairFullMachine.Refs ctx width) :
    (LatticeSecondPairFullMachine.secondPairInto (model := model) refs).size = 211 := by
  have areaFirst : (LatticeAreaRefresh.refreshInto (model := model) refs.machine.basis.first
    refs.machine.basis.second refs.area12).size = 27 := rfl
  have areaSecond : (LatticeAreaRefresh.refreshInto (model := model) refs.machine.basis.first
    refs.machine.basis.third refs.area13).size = 27 := rfl
  simp only [LatticeSecondPairFullMachine.secondPairInto,
    LatticeSecondPairFullMachine.areaBranchInto,
    LatticeSecondPairFullMachine.area13BranchInto, LatticeSecondPairFullMachine.sizeReductionInto,
    Circuit.circuit_seq_size, secondReduction_size, postReduction_size, areaFirst, areaSecond,
    secondLovasz_size]

private lemma gramRefresh_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeMetricMachine.refreshInto (model := model) refs.machine.basis refs.metric).size =
      59 := rfl

private lemma firstAdvance_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.firstAdvanceInto (model := model) refs).size = 3 := by
  rw [LatticeFixedFuelMachine.firstAdvanceInto, Circuit.circuit_ifBit_size]
  rfl

private lemma secondAdvance_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.secondAdvanceInto (model := model) refs).size = 3 := by
  rw [LatticeFixedFuelMachine.secondAdvanceInto, Circuit.circuit_ifBit_size]
  rfl

private lemma firstStep_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.firstStepInto (model := model) refs).size = 143 := by
  simp only [LatticeFixedFuelMachine.firstStepInto, LatticeFixedFuelMachine.firstTailInto,
    Circuit.circuit_seq_size, firstPair_size, firstAdvance_size, gramRefresh_size]

private lemma secondStep_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.secondStepInto (model := model) refs).size = 275 := by
  simp only [LatticeFixedFuelMachine.secondStepInto, LatticeFixedFuelMachine.secondTailInto,
    Circuit.circuit_seq_size, secondPair_size, secondAdvance_size, gramRefresh_size]

private lemma iterationBody_size (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.stepInto (model := model) refs).size = 421 := by
  simp only [LatticeFixedFuelMachine.stepInto, LatticeFixedFuelMachine.stepArm,
    LatticeFixedFuelMachine.nonDoneStepInto, LatticeFixedFuelMachine.nonDoneArm,
    Circuit.circuit_ifBit_size, Circuit.circuit_id_size,
    firstStep_size, secondStep_size]

/-- The original initialized LLL circuit stores its full body even when the fuel is zero. -/
lemma initializedLll_size (fuel : Nat) (refs : LatticeFixedFuelMachine.Refs ctx width) :
    (LatticeFixedFuelMachine.initializedInto (model := model) fuel refs).size = 486 := by
  have reset : (LatticeFixedFuelMachine.resetFirstInto (model := model) refs).size = 3 := rfl
  simp only [LatticeFixedFuelMachine.initializedInto, LatticeFixedFuelMachine.refreshResetInto,
    LatticeFixedFuelMachine.fixedFuelInto, Circuit.circuit_seq_size, Circuit.circuit_iterate_size,
    gramRefresh_size, reset, iterationBody_size]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
