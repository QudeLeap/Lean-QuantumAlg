/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Switch.Bit
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Distribution
import all QuantumAlg.Core.Execution.State.Support

/-!
# The actual paid prefix selects its complete preparation record

Selection is proved from the same returned prefix Store on the original valid
input support. Both arms retain their complete paths and arbitrary reference
blocks. Small inputs execute no random instruction; the large arm consumes the
same actual sample and original-point table record.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

attribute [local implicit_reducible] post code selected blank
  OffsetPoint.Runtime.Preparation.post Prefix.outputShape Prefix.resultCtx Prefix.post

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

private def selectedPart (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] (choice : Bool)
    (state : State ctx Reference (model.HiddenState × History)) :
    State (OffsetPoint.Runtime.Preparation.post ctx width baseCount) Reference
      (model.HiddenState × (History ×
        ((blank (model := model) ctx width baseCount).Path ⊕
          (OffsetPoint.Runtime.Preparation.code (model := model) baseCount input).Path))) :=
  match choice with
  | true => ((blank (model := model) ctx width baseCount).execute
      environment Reference state).mapHistory
        (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => ((OffsetPoint.Runtime.Preparation.code (model := model) baseCount input).execute
      environment Reference state).mapHistory
        (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

/-- A supported actual bit selects its real child and the corresponding complete path arm. -/
private lemma selected_execute_of_flag (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) (choice : Bool)
    (actual : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read flag).toBool = choice) :
    (selected (model := model) baseCount input flag).execute environment Reference state =
      selectedPart baseCount input environment Reference choice state := by
  cases choice <;>
    exact Circuit.execute_ifBit_fixed flag (blank (model := model) ctx width baseCount)
      (OffsetPoint.Runtime.Preparation.code baseCount input) environment Reference state _ actual

/-- The stored prefix flag is determined by the original valid runtime order on every live block. -/
lemma prefix_flag_of_support (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      EllipticCurve.Input.valid witness (entry.1.read input))
    (returned : Store (Prefix.post ctx capacity) ×
      (model.HiddenState × (History × (Prefix.code (model := model) input).Path)))
    (positive : 0 < (((Prefix.code (model := model) input).execute
      environment Reference state).block returned).mass) :
    (returned.1.read (Cutoff.flagRead (Prefix.flagRef ctx capacity))).toBool =
      decide (witness.instanceData.subgroupOrder ≤ cutoff capacity) := by
  rw [Prefix.code_execute witness input] at positive
  obtain ⟨original, same, originalPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  rw [← same]
  rw [prefix_record_flag witness input (original.1, original.2.1)
    (validInput original originalPositive)]
  change decide ((original.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity) = _
  rw [EllipticCurve.Input.read_orderRef,
    EllipticCurve.Input.valid_order witness (validInput original originalPositive)]

/-- The actual deterministic small arm contains the original scan record and empty allocation. -/
def smallRecord (baseCount : Nat) (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (before : Store ctx × model.HiddenState) :
    (Store (post ctx width capacity baseCount) × model.HiddenState) ×
      (code (model := model) baseCount input).Path :=
  let first := Prefix.record (environment := environment) witness input before
  ((blankStore width baseCount first.1.1, first.1.2),
    (first.2, Sum.inl (blankPath (model := model) (Prefix.post ctx capacity) width baseCount)))

/-- Every valid small input follows only its paid scan and real empty allocation arm. -/
lemma code_small_execute (baseCount : Nat) (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      EllipticCurve.Input.valid witness (entry.1.read input))
    (small : witness.instanceData.subgroupOrder ≤ cutoff capacity) :
    (code (model := model) baseCount input).execute environment Reference state =
      Eq.mp
        (congrArg (fun register : Register => ExecutionState
          (Store (post ctx width capacity baseCount) ×
            (model.HiddenState × (History × (code (model := model) baseCount input).Path)))
          (Register.prod register Reference)) (post_register ctx width capacity baseCount).symm)
        (state.mapClassical (fun entry =>
          let result := smallRecord baseCount witness input environment (entry.1, entry.2.1)
          (result.1.1, (result.1.2, (entry.2.2, result.2))))) := by
  change ((Prefix.code (model := model) input).seq
    (selected baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)))).execute environment Reference state = _
  rw [Circuit.execute_seq]
  rw [selected_execute_of_flag baseCount (Prefix.liftInput capacity input)
    (Cutoff.flagRead (Prefix.flagRef ctx capacity)) environment Reference _ true (by
      intro entry positive
      simpa only [small, decide_true] using
        prefix_flag_of_support witness input environment Reference state validInput entry positive)]
  dsimp only [selectedPart]
  rw [blank_execute]
  dsimp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  rw [RetainedCells.mapClassical_register_transport
    (R := ctx.register) (S := (post ctx width capacity baseCount).register)
    (Reference := Reference) (h := (post_register ctx width capacity baseCount).symm)
    (first := Classical.decEq _)]
  rw [Prefix.code_execute witness input]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  congr 1
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The same returned small record contains the fitted solution and preserves every caller read. -/
lemma smallRecord_correct (baseCount : Nat) (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (before : Store ctx × model.HiddenState)
    (validInput : EllipticCurve.Input.valid witness (before.1.read input))
    (small : witness.instanceData.subgroupOrder ≤ cutoff capacity) :
    ∃ scalar < witness.instanceData.subgroupOrder,
      (CShape.wordOfNat (capacity + 4) scalar).toNat = scalar ∧
      scalar • witness.instanceData.basePoint.toMathlib =
        witness.instanceData.targetPoint.toMathlib ∧
      (smallRecord baseCount witness input environment before).1.1.read
          (resultRead ctx width capacity baseCount) =
        .optionSome (CShape.wordOfNat (capacity + 4) scalar) ∧
      (smallRecord baseCount witness input environment before).1.1.read
          (flagRead ctx width capacity baseCount) = .bit true ∧
      ∀ {shape : CShape} (observed : CInputRef ctx shape),
        (smallRecord baseCount witness input environment before).1.1.read
          (originalInput baseCount observed) = before.1.read observed := by
  have order : (before.1.read (EllipticCurve.Input.orderRef input)).toNat =
      witness.instanceData.subgroupOrder := EllipticCurve.Input.valid_order witness validInput
  have smallRaw : (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤ cutoff capacity :=
    order.trans_le small
  obtain ⟨scalar, bounded, fitted, solution, actual⟩ :=
    Prefix.record_small (environment := environment) witness input before validInput smallRaw
  refine ⟨scalar, bounded.trans_eq order, fitted, solution, ?_, ?_, ?_⟩
  · change (blankStore width baseCount _).read
      (OffsetPoint.Runtime.Preparation.originalInput baseCount
        (.storage (Prefix.resultRef ctx capacity).toCStorageRef)) = _
    rw [blankStore_read, actual, Store.read_write_same]
  · change (blankStore width baseCount _).read
      (OffsetPoint.Runtime.Preparation.originalInput baseCount
        (Cutoff.flagRead (Prefix.flagRef ctx capacity))) = _
    rw [blankStore_read, prefix_record_flag witness input before validInput]
    simp only [smallRaw, decide_true]
  · intro shape observed
    exact (blankStore_read width baseCount _ (Prefix.liftInput capacity observed)).trans
      (prefix_record_read witness input before validInput observed)

/-- Rejected actual orders execute one sample and preserve its legal offset and original tables. -/
lemma code_large_sampleRecord (baseCount : Nat)
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment)
    (large : ¬ witness.instanceData.subgroupOrder ≤ cutoff capacity) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store (post ctx width capacity baseCount) × model.HiddenState) ×
          (code (model := model) baseCount input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (∀ entry, 0 < (state.block entry).mass →
          EllipticCurve.Input.valid witness (entry.1.read input)) →
        (code (model := model) baseCount input).execute environment Reference state =
          Eq.mp
            (congrArg (fun register : Register => ExecutionState
              (Store (post ctx width capacity baseCount) ×
                (model.HiddenState × (History × (code (model := model) baseCount input).Path)))
              (Register.prod register Reference))
              (post_register ctx width capacity baseCount).symm)
            ((kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
              (fun entry =>
                let result := step (entry.1.1, entry.1.2.1) entry.2
                (result.1.1, (result.1.2, (entry.1.2.2, result.2)))))) ∧
      (∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        let scalar := OffsetSampler.Native.offsetNat witness.instanceData.subgroupOrder
          (BitWord.Random.sampleEquiv capacity sample).val
        WindowTables.Outer.Preparation.Signed.Constants (tableFrame ctx width capacity baseCount)
            witness.curve (step before sample).1.1 ∧
          WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
            (tableFrame ctx width capacity baseCount) witness.instanceData.basePoint
            witness.instanceData.targetPoint (step before sample).1.1 ∧
          (step before sample).1.1.read (offsetRead ctx width capacity baseCount) =
            OffsetPoint.Runtime.Preparation.rawOffset witness scalar ∧
          1 ≤ scalar ∧ scalar < witness.instanceData.subgroupOrder ∧ scalar < 2 ^ capacity ∧
          scalar • witness.instanceData.basePoint.toMathlib ≠ 0 ∧
          (step before sample).1.1.read (resultRead ctx width capacity baseCount) = .optionNone ∧
          (step before sample).1.1.read (flagRead ctx width capacity baseCount) = .bit false ∧
          ∀ {shape : CShape} (observed : CInputRef ctx shape),
            (step before sample).1.1.read (originalInput baseCount observed) =
              before.1.read observed) ∧
      ∀ (before : Store ctx × model.HiddenState),
        EllipticCurve.Input.valid witness (before.1.read input) →
        (BitWord.Random.uniformBits capacity).map
            (fun sample =>
              (step before sample).1.1.read (offsetRead ctx width capacity baseCount)) =
          (ModuloSamplerProbe.moduloPMF (2 ^ capacity) (witness.instanceData.subgroupOrder - 1)
            (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
            (by have := witness.order_le_capacity; omega)).map
              (fun index => OffsetPoint.Runtime.Preparation.rawOffset witness (1 + index.val)) := by
  have range : 3 < witness.instanceData.subgroupOrder := by
    unfold cutoff SuccessParameters.subgroupCutoff SuccessParameters.shiftedWidth at large
    omega
  obtain ⟨tail, equation, correct, distribution⟩ :=
    OffsetPoint.Runtime.Preparation.code_distributionRecord (model := model) baseCount witness
      (Prefix.liftInput capacity input) environment range
  let step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
      (Store (post ctx width capacity baseCount) × model.HiddenState) ×
        (code (model := model) baseCount input).Path := fun before sample =>
    let first := Prefix.record (environment := environment) witness input before
    let second := tail first.1 sample
    (second.1, (first.2, Sum.inr second.2))
  have validPrefix (before : Store ctx × model.HiddenState)
      (validInput : EllipticCurve.Input.valid witness (before.1.read input)) :
      EllipticCurve.Input.valid witness
        ((Prefix.record (environment := environment) witness input before).1.1.read
          (Prefix.liftInput capacity input)) := by
    rw [prefix_record_read witness input before validInput input]
    exact validInput
  refine ⟨step, ?_, ?_, ?_⟩
  · intro reference history historyFinite state validInput
    change ((Prefix.code (model := model) input).seq
      (selected baseCount (Prefix.liftInput capacity input)
        (Cutoff.flagRead (Prefix.flagRef ctx capacity)))).execute environment reference state = _
    rw [Circuit.execute_seq]
    rw [selected_execute_of_flag baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)) environment reference _ false (by
        intro entry positive
        simpa only [large, decide_false] using
          prefix_flag_of_support witness input environment reference state validInput
            entry positive)]
    dsimp only [selectedPart]
    rw [equation]
    dsimp only [State.mapHistory]
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    rw [RetainedCells.mapClassical_register_transport
      (R := ctx.register) (S := (post ctx width capacity baseCount).register)
      (Reference := reference) (h := (post_register ctx width capacity baseCount).symm)
      (first := Classical.decEq _)]
    rw [Prefix.code_execute witness input]
    rw [kernelChoice_mapClassical (R := Register.prod ctx.register reference)
      (afterMap := Classical.decEq _)]
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
      ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    congr 1
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro before sample validInput
    have actual := correct (Prefix.record (environment := environment) witness input before).1
      sample (validPrefix before validInput)
    have order : (before.1.read (EllipticCurve.Input.orderRef input)).toNat =
        witness.instanceData.subgroupOrder := EllipticCurve.Input.valid_order witness validInput
    have rejected : ¬ (before.1.read (EllipticCurve.Input.orderRef input)).toNat ≤
        cutoff capacity := by rw [order]; exact large
    have prefixCorrect :=
      Prefix.record_large (environment := environment) witness input before rejected
    have frame {shape : CShape} (observed : CInputRef (Prefix.post ctx capacity) shape) :=
      actual.2.2.2.2.2.2.2 observed
    refine ⟨actual.1, actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2.1,
      actual.2.2.2.2.2.1, actual.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · exact (frame (.storage (Prefix.resultRef ctx capacity).toCStorageRef)).trans prefixCorrect.2.1
    · exact (frame (Cutoff.flagRead (Prefix.flagRef ctx capacity))).trans prefixCorrect.2.2
    · intro shape observed
      exact (frame (Prefix.liftInput capacity observed)).trans
        (prefix_record_read witness input before validInput observed)
  · intro before validInput
    exact distribution (Prefix.record (environment := environment) witness input before).1
      (validPrefix before validInput)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
