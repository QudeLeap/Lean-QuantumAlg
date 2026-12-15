/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Support
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Probability
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # The same canonical run restores its input and exposes small results or paid offsets. -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
open Execution
noncomputable section

lemma canonicalRun_restoresBorrowed {model : ExecutionModel} [BitWord.Selected model]
    (width scalarWidth : Nat) (environment : model.Environment) {Reference : Register}
    (supplied : OracleInput model.classicalOracles
      (Input.Context.pre model.kind width scalarWidth) Reference) :
    (canonicalRun (model := model) width scalarWidth).RestoresBorrowed environment supplied := by
  exact AlgorithmRun.restoresBorrowed_of_noBorrowedQuantum
    (canonicalRun (model := model) width scalarWidth) (by rfl) supplied

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
open Execution
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma canonicalRun_small_record_correct
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register)
    (state : State (Input.Context.pre .quantum width scalarWidth) Reference services.HiddenState)
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
    ∀ record : run.Record,
      0 < ((run.execute environment Reference state).block record).mass →
      ∃ scalar < witness.instanceData.subgroupOrder,
        (CShape.wordOfNat (scalarWidth + 4) scalar).toNat = scalar ∧
        scalar • witness.instanceData.basePoint.toMathlib =
          witness.instanceData.targetPoint.toMathlib ∧
        run.result record = .optionSome (CShape.wordOfNat (scalarWidth + 4) scalar) ∧
        record.1.read (flagRead (Input.Context.pre .quantum width scalarWidth)
          width scalarWidth (windowBaseCount scalarWidth)) = .bit true ∧
        ∀ {shape : CShape}
          (observed : CInputRef (Input.Context.pre .quantum width scalarWidth) shape),
          record.1.read (originalInput (windowBaseCount scalarWidth) observed) =
            record.2.2.1.read observed := by
  let ctx := Input.Context.pre .quantum width scalarWidth
  let input := Input.Context.reference .quantum width scalarWidth
  let count := windowBaseCount scalarWidth
  let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
  let recorded := state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  have recordedValid : ∀ entry, 0 < (recorded.block entry).mass →
      Input.valid witness (entry.1.read input) := by
    intro entry positive
    obtain ⟨before, same, beforePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state
        (fun original => (original.1, (original.2, original.1))) entry).mp positive
    rw [← same]
    exact validInput before beforePositive
  have originalStore : ∀ entry, 0 < (recorded.block entry).mass → entry.1 = entry.2.2 := by
    intro entry positive
    obtain ⟨before, same, _beforePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff state
        (fun original => (original.1, (original.2, original.1))) entry).mp positive
    rw [← same]
  dsimp only
  intro record positive
  change (Store (post ctx width scalarWidth count) ×
    ((EncodedBit.StoredWordInput.model services).HiddenState ×
      (Store ctx × (code (model := EncodedBit.StoredWordInput.model services) count input).Path)))
    at record
  change 0 < (((code (model := EncodedBit.StoredWordInput.model services) count input).execute
    environment Reference recorded).block record).mass at positive
  obtain ⟨before, same, beforePositive⟩ :=
    (Support.code_small_block_mass_pos_iff
      (model := EncodedBit.StoredWordInput.model services) (ctx := ctx)
      (width := width) (capacity := scalarWidth) (History := Store ctx)
      (baseCount := count) (witness := witness) (input := input)
      (environment := environment) (Reference := Reference) (state := recorded)
      (validInput := recordedValid) (small := small) (value := record)).mp positive
  rw [← same]
  obtain ⟨scalar, bounded, fitted, solution, returned, flag, preserved⟩ :=
    smallRecord_correct
      (model := EncodedBit.StoredWordInput.model services) (ctx := ctx)
      (width := width) (capacity := scalarWidth)
      (baseCount := count) (witness := witness) (input := input)
      (environment := environment) (before := (before.1, before.2.1))
      (validInput := recordedValid before beforePositive) (small := small)
  refine ⟨scalar, bounded, fitted, solution, ?_, flag, ?_⟩
  · change (smallRecord count witness input environment (before.1, before.2.1)).1.1.read
      (resultRead ctx width scalarWidth count) = _
    exact returned
  · intro shape observed
    exact (preserved observed).trans
      (congrArg (fun store : Store ctx => store.read observed)
        (originalStore before beforePositive))

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma canonicalRun_large_offset_event_probability
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    {Reference : Register}
    (supplied : OracleInput services
      (Input.Context.pre .quantum width scalarWidth) Reference)
    (validInput : ∀ entry, 0 < (supplied.state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) :
    let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
    ((run.executionDistribution environment supplied).map (fun record => event (record.1.read
      (offsetRead (Input.Context.pre .quantum width scalarWidth)
        width scalarWidth (windowBaseCount scalarWidth))))) true =
      offsetEventLaw width scalarWidth witness event true := by
  let ctx := Input.Context.pre .quantum width scalarWidth
  let run := canonicalRun (model := EncodedBit.StoredWordInput.model services) width scalarWidth
  let recorded := supplied.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))
  have recordedValid : ∀ entry, 0 < (recorded.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)) := by
    intro entry positive
    obtain ⟨before, same, beforePositive⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff supplied.state
        (fun original => (original.1, (original.2, original.1))) entry).mp positive
    rw [← same]
    exact validInput before beforePositive
  have recordedMass : recorded.mass = 1 :=
    (supplied.state.mapClassical_mass _).trans supplied.normalized
  have actual := canonical_large_offset_event_mass width scalarWidth services witness
    environment Reference recorded recordedValid large event
  change (∑ record, if event (record.1.read
    (offsetRead ctx width scalarWidth (windowBaseCount scalarWidth))) = true
    then ((run.execute environment Reference supplied.state).block record).mass else 0) =
      recorded.mass * (offsetEventLaw width scalarWidth witness event true).toReal at actual
  rw [recordedMass, one_mul] at actual
  let observe : run.Record → Bool := fun record => event (record.1.read
    (offsetRead ctx width scalarWidth (windowBaseCount scalarWidth)))
  have mapped := ExecutionState.toPMF_mapClassical
    (run.execute environment Reference supplied.state) (run.execute_normalized environment supplied)
    observe
  have atTrue := congrArg (fun measure : PMF Bool => measure true) mapped
  rw [ExecutionState.toPMF_apply, ExecutionState.mapClassical_block_mass] at atTrue
  change (((run.execute environment Reference supplied.state).toPMF
    (run.execute_normalized environment supplied)).map observe) true = _
  rw [← atTrue]
  change ENNReal.ofReal (∑ record, if event (record.1.read
    (offsetRead ctx width scalarWidth (windowBaseCount scalarWidth))) = true
    then ((run.execute environment Reference supplied.state).block record).mass else 0) = _
  rw [actual, ENNReal.ofReal_toReal
    ((offsetEventLaw width scalarWidth witness event).apply_ne_top true)]

end
end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation.Observation
