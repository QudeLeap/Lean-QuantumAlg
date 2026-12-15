/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalized.Inputs
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope.StoreUnitaryRecord
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.OriginalLabel
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Normalize.Execution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Stage
import all QuantumAlg.Components.Classical.ConstantWord.Semantics
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-! # Execute the actual normalized stage on arbitrary original caller stores -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution Execution.ClassicalWorkspace ClassicalRoutines

noncomputable section

variable {ctx : RuntimeCtx .quantum} {N : Nat}
  (cells : Cells ctx (normalizationShapes N))
  (wires : (layout N).wires = ctx.quantumLayout.wires)
  (parameter : CInputRef ctx (ParameterShape N))
  (environment : (model N).Environment)

private abbrev modulusKnown : Store ctx → Prop :=
  fun store => (store.read (modulusInput cells)).toNat = N

private abbrev canonicalStage := scopedStage wires (modulusInput cells)
  (normalizedInput cells parameter)

private abbrev canonicalOperator := oldStageOperator wires (normalizedInput cells parameter)
  environment

/-- Execute the real stage after the two actual arithmetic operations, preserving held reads. -/
lemma normalizedStageBody_storeUnitaryRecord (input : Input N) (distinct : cells.Distinct)
    (rawFree : (modulusCell cells).key ∉ parameter.storageKeys) :
    ∃ record : Store ctx → Store ctx × (normalizedStageBody cells wires parameter).Path,
      Circuit.HasStoreUnitaryRecordOn (fun _ => True)
        (normalizedStageBody cells wires parameter) record
        (oldStageOperator wires parameter environment) environment ∧
      ∀ (store : Store ctx) {shape : CShape} (observer : CInputRef ctx shape),
        (modulusCell cells).key ∉ observer.storageKeys →
        (divisionCell cells).key ∉ observer.storageKeys →
        (generatorCell cells).key ∉ observer.storageKeys →
          (record store).1.read observer = store.read observer := by
  let _ : NeZero N := input.neZero
  obtain ⟨stageRecord, stageLaw, stageKeeps⟩ := scopedStage_canonicalStoreUnitaryRecord wires
    (modulusInput cells) (normalizedInput cells parameter) input environment
  let loaded := modulusLoadRecord cells
  let reduced := generatorReductionRecord cells parameter
  let first := modulusLoad cells
  let middle := generatorReduction cells parameter
  let last := canonicalStage cells wires parameter
  let lastOperator := canonicalOperator cells wires parameter environment
  let next : Store ctx → Prop := modulusKnown cells
  let prepared : Store ctx → Prop := canonicalInputs (modulusInput cells)
    (normalizedInput cells parameter)
  have reduceLaw : Circuit.HasStoreUnitaryRecordOn next middle reduced (fun _ => 1)
      environment := by
    intro Reference History historyFinite state _
    exact normalizeGenerator_storeUnitaryRecord (.first parameter) (modulusInput cells)
      (divisionCell cells) (generatorCell cells) environment Reference state (fun _ _ => trivial)
  have rest := Circuit.HasStoreUnitaryRecordOn.seq middle last reduced stageRecord
    (fun _ => 1) lastOperator environment next prepared reduceLaw stageLaw
    (fun store known => (generatorReduction_canonical cells parameter input distinct store known).1)
  have entire := Circuit.HasStoreUnitaryRecordOn.seq first (middle.seq last) loaded
    (Circuit.sequenceStoreRecord middle last reduced stageRecord) (fun _ => 1)
    (fun store => lastOperator (reduced store).1 * 1) environment
    (fun _ => True) next (modulusLoad_storeUnitaryRecord cells environment) rest
    (fun store _ => modulusLoad_exact cells store)
  refine ⟨_, entire.congr_operator ?_, ?_⟩
  · intro store _
    simp only [mul_one]
    have reducedWord := (generatorReduction_canonical cells parameter input distinct
      (loaded store).1 (modulusLoad_exact cells store)).2
    have originalParameter : (loaded store).1.read parameter = store.read parameter :=
      ConstantWord.constantWord_fold_read_other (model := model N) (modulusCell cells)
        _ parameter rawFree store
    rw [originalParameter] at reducedWord
    exact congrArg (fun member => UnitaryCircuit.matrix member environment.quantum)
      (Native.declaredMember_eq_of_first_mod (stageWires wires) _ _ reducedWord)
  · intro store shape observer freeLoad freeDiv freeGen
    let actual := (reduced (loaded store).1).1
    have stageEq : (stageRecord actual).1 = actual :=
      Transport.workspaceTransport_readsAs_id_iff.mp
        (stageKeeps actual actual (Transport.workspaceTransport_readsAs_id actual))
    change (stageRecord actual).1.read observer = _
    rw [stageEq]
    refine (generatorReduction_keeps cells parameter (loaded store).1 observer
      freeDiv freeGen).trans ?_
    exact ConstantWord.constantWord_fold_read_other (model := model N) (modulusCell cells)
      _ observer freeLoad store

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
