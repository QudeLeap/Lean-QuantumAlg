/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Tables

/-!
# One complete record for actual offset sampling and original-point tables

The native sample, scalar multiplication, unpack and finite table program form
one execution with the original full reference and history. Its actual raw
offset cell retains the same sampled multiple while the actual tables describe
G and negative Q from the original input. All original caller reads survive both stages.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The same actual sample record includes every preparation step and both returned outputs. -/
lemma code_sampleRecord (baseCount : Nat)
    (witness : EllipticCurve.Input.Witness width capacity)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (environment : model.Environment) (large : 3 < witness.instanceData.subgroupOrder) :
    ∃ step : Store ctx × model.HiddenState → CShape.Value (.bits capacity) →
        (Store (post ctx width baseCount) × model.HiddenState) ×
          (code (model := model) baseCount input).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (code (model := model) baseCount input).execute environment Reference state =
          Eq.mp
            (congrArg
              (fun register : Register =>
                ExecutionState
                  (Store (post ctx width baseCount) ×
                    (model.HiddenState × (History × (code (model := model) baseCount input).Path)))
                  (Register.prod register Reference))
              (post_register ctx width baseCount).symm)
            ((kernelChoice state (fun _ => BitWord.Random.uniformBits capacity)).mapClassical
              (fun entry =>
                let result := step (entry.1.1, entry.1.2.1) entry.2
                (result.1.1, (result.1.2, (entry.1.2.2, result.2)))))) ∧
      ∀ (before : Store ctx × model.HiddenState) (sample : CShape.Value (.bits capacity)),
        EllipticCurve.Input.valid witness (before.1.read input) →
        WindowTables.Outer.Preparation.Signed.Constants (tableFrame ctx width baseCount)
            witness.curve (step before sample).1.1 ∧
          WindowTables.Outer.Preparation.Signed.pairedRows witness.curve
            (tableFrame ctx width baseCount) witness.instanceData.basePoint
            witness.instanceData.targetPoint (step before sample).1.1 ∧
          (step before sample).1.1.read (offsetRead ctx width baseCount) =
            CShape.unpackEllipticCurvePoint width
              (sampledPoint witness (before.1.read (EllipticCurve.Input.orderRef input)) sample) ∧
          ∀ {shape : CShape} (observed : CInputRef ctx shape),
            (step before sample).1.1.read (originalInput baseCount observed) =
              before.1.read observed := by
  obtain ⟨sampleStep, sampleEquation, sampleCorrect, sampleFrame⟩ :=
    retained_sampleRecord_frame (model := model) (environment := environment) witness input
  obtain ⟨tableStep, tableEquation, tableCorrect⟩ :=
    tables_actualRecord_frame (model := model) baseCount witness input environment large
  let step := fun (before : Store ctx × model.HiddenState)
      (sample : CShape.Value (.bits capacity)) =>
    let sampled := sampleStep before sample
    let prepared := tableStep sampled.1
    (prepared.1, (sampled.2, prepared.2))
  refine ⟨step, ?_, ?_⟩
  · intro reference history historyFinite state
    change ((retained (model := model) input).seq (tables baseCount input)).execute
      environment reference state = _
    rw [Circuit.execute_seq, tableEquation]
    dsimp only [State.mapHistory]
    rw [RetainedCells.mapClassical_register_transport
      (R := (resultCtx ctx width).register) (S := (post ctx width baseCount).register)
      (Reference := reference) (h := (post_register ctx width baseCount).symm)
      (first := Classical.decEq _)]
    rw [sampleEquation]
    rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
      ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
    congr 1
    exact ExecutionState.executionState_mapClassical_congr _ rfl
  · intro before sample validInput
    have inputRead : (sampleStep before sample).1.1.read (afterOffset input) =
        before.1.read input := sampleFrame before sample validInput input
    have validSampled : EllipticCurve.Input.valid witness
        ((sampleStep before sample).1.1.read (afterOffset input)) := by
      rw [inputRead]
      exact validInput
    have actualTables := (tableCorrect (sampleStep before sample).1).2 validSampled
    refine ⟨actualTables.1, actualTables.2, ?_, ?_⟩
    · have kept : (tableStep (sampleStep before sample).1).1.1.read
          (offsetRead ctx width baseCount) =
            (sampleStep before sample).1.1.read (.storage (resultRef ctx width).toCStorageRef) :=
        (tableCorrect (sampleStep before sample).1).1
          (.storage (resultRef ctx width).toCStorageRef)
      change (tableStep (sampleStep before sample).1).1.1.read
        (offsetRead ctx width baseCount) = _
      rw [kept, sampleCorrect before sample validInput]
      exact Store.read_write_same _ _ _
    · intro shape observed
      exact ((tableCorrect (sampleStep before sample).1).1 (afterOffset observed)).trans
        (sampleFrame before sample validInput observed)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
