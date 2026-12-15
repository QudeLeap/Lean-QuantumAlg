/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.NearestPlane.Program.Resources
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Complete static size of the actual three-phase nearest-plane circuit -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines.NumberTheory.SignedWord

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

private lemma signed_magnitude_size (raw : CInputRef ctx (.unsignedWord width))
    (sign : CWriteRef ctx .bit) (work : CWriteRef ctx (.unsignedWord width)) :
    (normalizeMagnitude (model := model) raw sign work).size = 7 := by
  cases width <;>
    simp only [normalizeMagnitude, classifySign, selectMagnitude, magnitudeArm, BitWord.instruction,
      Circuit.circuit_seq_size, Circuit.circuit_classical_size, Circuit.circuit_ifBit_size]

private lemma rounded_prepare_size (refs : RoundedDiv.BodyRefs ctx width) :
    (RoundedDiv.prepare (model := model) refs).size = 13 := by
  unfold RoundedDiv.prepare RoundedDiv.normalizeMagnitude
  rw [Circuit.circuit_seq_size, signed_magnitude_size]
  rfl

private lemma rounded_rounding_size (refs : RoundedDiv.BodyRefs ctx width) :
    (RoundedDiv.roundingArm (model := model) refs).size = 7 := by
  simp only [RoundedDiv.roundingArm, RoundedDiv.correctionInto, RoundedDiv.correctionChoice,
    BitWord.instruction, Circuit.circuit_seq_size, Circuit.circuit_classical_size,
    Circuit.circuit_ifBit_size, Circuit.circuit_id_size]

private lemma rounded_finish_size (refs : RoundedDiv.BodyRefs ctx width) :
    (RoundedDiv.finish (model := model) refs).size = 7 := by
  simp only [RoundedDiv.finish, RoundedDiv.restoreInto, RoundedDiv.restoreChoice,
    BitWord.instruction, Circuit.circuit_seq_size, Circuit.circuit_classical_size,
    Circuit.circuit_ifBit_size, Circuit.circuit_id_size]

private lemma rounded_division_size (refs : RoundedDiv.BodyRefs ctx width) :
    (RoundedDiv.body (model := model) refs).size = 31 := by
  simp only [RoundedDiv.body, Circuit.circuit_seq_size, rounded_prepare_size,
    rounded_rounding_size, rounded_finish_size, RoundedDiv.divide, BitWord.instruction,
    Circuit.circuit_classical_size]

private lemma nearest_first_size (refs : LatticeNearestPlaneFirst.Refs ctx width) :
    (LatticeNearestPlaneFirst.firstInto (model := model) refs).size = 63 := by
  have dot : (LatticeDotRefresh.refreshInto (model := model) refs.target refs.basis.first
    (LatticeNearestPlaneFirst.numeratorDotRefs refs)).size = 9 := rfl
  have norm : (LatticeNormRefresh.refreshInto (model := model) refs.basis.first
    (LatticeNearestPlaneFirst.denominatorNormRefs refs)).size = 9 := rfl
  have reduce : (LatticeArithmetic.pointReduce (model := model) (writeInput refs.division.output)
    refs.basis.first refs.target refs.reduceProduct).size = 11 := rfl
  simp only [LatticeNearestPlaneFirst.firstInto, Circuit.circuit_seq_size, dot, norm,
    rounded_division_size, reduce]

private lemma nearest_second_size (refs : LatticeNearestPlaneSecond.Refs ctx width) :
    (LatticeNearestPlaneSecond.secondInto (model := model) refs).size = 117 := by
  have prepared : (LatticeNearestPlaneSecond.secondPrefixInto (model := model) refs).size =
    67 := rfl
  have numerator : (LatticeNearestPlaneSecond.numeratorInto (model := model) refs).size = 5 := rfl
  have reduce : (LatticeArithmetic.pointReduce (model := model) (writeInput refs.division.output)
    refs.basis.second refs.target refs.reduceProduct).size = 11 := rfl
  simp only [LatticeNearestPlaneSecond.secondInto, Circuit.circuit_seq_size, prepared, numerator,
    rounded_division_size, reduce]

private lemma nearest_third_size (refs : LatticeNearestPlaneThird.Refs ctx width) :
    (LatticeNearestPlaneThird.thirdInto (model := model) refs).size = 95 := by
  have prepared : (LatticeNearestPlaneThird.thirdMetricPrefixInto (model := model) refs).size =
    37 := rfl
  have signed : (LatticeNearestPlaneThird.numeratorSignInto (model := model) refs).size = 5 := by
    simp only [LatticeNearestPlaneThird.numeratorSignInto,
      LatticeNearestPlaneThird.numeratorNegateInto, magnitudeArm, BitWord.instruction,
      Circuit.circuit_ifBit_size, Circuit.circuit_seq_size, Circuit.circuit_classical_size,
      Circuit.circuit_id_size]
  have reduce : (LatticeArithmetic.pointReduce (model := model) (writeInput refs.division.output)
    refs.basis.third refs.target refs.reduceProduct).size = 11 := rfl
  simp only [LatticeNearestPlaneThird.thirdInto, LatticeNearestPlaneThird.thirdNormalizeInto,
    Circuit.circuit_seq_size, prepared, signed, signed_magnitude_size,
    rounded_division_size, reduce]

/-- The actual stored program includes both arms of each sign and rounding decision. -/
lemma threeInto_size (refs : LatticeNearestPlaneThree.Refs ctx width) :
    (LatticeNearestPlaneThree.threeInto (model := model) refs).size = 277 := by
  simp only [LatticeNearestPlaneThree.threeInto, Circuit.circuit_seq_size,
    nearest_first_size, nearest_second_size, nearest_third_size]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
