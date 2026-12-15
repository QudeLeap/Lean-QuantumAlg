/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Interpret

/-! # Select the original protected read in every exact recorded instrument block -/

namespace QuantumAlg.Execution.Instrument

open scoped BigOperators

noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allows : Bool}
  {environment : (ExecutionModel.quantum gates oracles operations services).Environment}
  {code : Circuit (.quantum gates oracles operations services) ctx ctx allows}
  {Outcome : Type} [Fintype Outcome]

/-- Selecting a retained read commutes with actual execution whenever every recorded output
preserves it. -/
lemma selectClassical_execute_of_record {Value History : Type} [DecidableEq Value] [Fintype History]
    {Reference : Register} (instrument : Instrument code Outcome environment)
    (state : State ctx Reference (services.HiddenState × History))
    (observe : Store ctx → Value) (value : Value)
    (preserved : ∀ store outcome, observe (instrument.record store outcome).1 = observe store) :
    ((code.execute environment Reference state).selectClassical
      (fun label => observe label.1) value) =
      code.execute environment Reference
        (state.selectClassical (fun label => observe label.1) value) := by
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  rw [ExecutionState.selectClassical_block]
  have sameRead (entry : Store ctx × (services.HiddenState × History)) (outcome : Outcome)
      (same : retainedRecord (services := services) instrument.record entry outcome = result) :
      observe entry.1 = observe result.1 := by
    have read := congrArg (fun label : Store ctx × (services.HiddenState × (History × code.Path)) =>
      observe label.1) same
    exact (preserved entry.1 outcome).symm.trans read
  by_cases selected : observe result.1 = value
  · rw [ite_eq_left selected, instrument.blocks, instrument.blocks]
    apply Finset.sum_congr rfl
    intro entry _
    apply Finset.sum_congr rfl
    intro outcome _
    by_cases same : retainedRecord (services := services) instrument.record entry outcome = result
    · have keep := (sameRead entry outcome same).trans selected
      rw [ite_eq_left same, ite_eq_left same, ExecutionState.selectClassical_block,
        ite_eq_left keep]
    · rw [ite_eq_right same, ite_eq_right same]
  · rw [ite_eq_right selected, DensityOperator.zero_matrix, instrument.blocks]
    symm
    apply Finset.sum_eq_zero
    intro entry _
    apply Finset.sum_eq_zero
    intro outcome _
    by_cases same : retainedRecord (services := services) instrument.record entry outcome = result
    · have discard : observe entry.1 ≠ value :=
      fun keep => selected ((sameRead entry outcome same).symm.trans keep)
      rw [ite_eq_left same, ExecutionState.selectClassical_block, ite_eq_right discard,
        DensityOperator.zero_matrix]
      simp
    · rw [ite_eq_right same]

/-- The actual instrument preserves the entire incoming mass of a protected caller read. -/
lemma selectedMass_execute_of_record {Value History : Type} [DecidableEq Value] [Fintype History]
    {Reference : Register} (instrument : Instrument code Outcome environment)
    (state : State ctx Reference (services.HiddenState × History))
    (observe : Store ctx → Value) (value : Value)
    (preserved : ∀ store outcome, observe (instrument.record store outcome).1 = observe store) :
    ((code.execute environment Reference state).selectClassical
      (fun label => observe label.1) value).mass =
      (state.selectClassical (fun label => observe label.1) value).mass := by
  rw [selectClassical_execute_of_record instrument state observe value preserved,
    Circuit.execute_mass]

end

end QuantumAlg.Execution.Instrument
