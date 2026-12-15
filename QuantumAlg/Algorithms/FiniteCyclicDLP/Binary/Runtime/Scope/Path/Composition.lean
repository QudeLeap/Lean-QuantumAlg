/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.PositivePath
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Selection.Support

/-! # An actual positive history supplies both chronological paths and the chosen guard arm -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private lemma positivePath_sequence {model : ExecutionModel}
    {pre mid post : RuntimeCtx model.kind} (first : Circuit model pre mid)
    (second : Circuit model mid post) (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State pre Reference (model.HiddenState × H))
    (earlier : first.Path → Prop) (later : second.Path → Prop)
    (prior : PositivePath first environment state earlier)
    (after : PositivePath second environment (first.execute environment Reference state) later) :
    PositivePath (first.seq second) environment state
      (fun path => earlier path.1 ∧ later path.2) := by
  intro row positive
  rw [Circuit.execute_seq environment first second state] at positive
  let between := first.execute environment Reference state
  let output := second.execute environment Reference between
  obtain ⟨result, matching, reached⟩ :=
    (Circuit.switch_mapHistory_positive output seqHistory row).mp positive
  obtain ⟨firstRecord, retained, live⟩ :=
    positiveEarlierHistory second environment Reference between result reached
  have firstPath : firstRecord.2.2.2 = row.2.2.2.1 :=
    (congrArg Prod.snd retained).trans (congrArg (fun entry => entry.2.2.2.1) matching)
  have secondPath : result.2.2.2 = row.2.2.2.2 :=
    congrArg (fun entry => entry.2.2.2.2) matching
  exact ⟨firstPath ▸ prior firstRecord live, secondPath ▸ after result reached⟩

private lemma positivePath_ifBit_true {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (input : CInputRef ctx .bit) (yes no : Circuit model ctx ctx)
    (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State ctx Reference (model.HiddenState × H))
    (fixed : ∀ row, 0 < (state.block row).mass → (row.1.read input).toBool = true)
    (good : yes.Path → Prop) (chosen : PositivePath yes environment state good) :
    PositivePath (Circuit.ifBit input yes no) environment state (fun path =>
      match path with
      | .inl selected => good selected
      | .inr _ => False) := by
  intro row positive
  rw [fixedBit_execution input yes no environment Reference state true fixed] at positive
  let update (record : model.HiddenState × (H × yes.Path)) :
      model.HiddenState × (H × (yes.Path ⊕ no.Path)) :=
    (record.1, (record.2.1, .inl record.2.2))
  let after := yes.execute environment Reference state
  change 0 < ((after.mapHistory update).block row).mass at positive
  obtain ⟨actual, equal, live⟩ :=
    (Circuit.switch_mapHistory_positive after update row).mp positive
  have same : Sum.inl actual.2.2.2 = row.2.2.2 := congrArg (fun entry => entry.2.2.2) equal
  rw [← same]
  exact chosen actual live

private lemma positivePath_ifBit_false {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (input : CInputRef ctx .bit) (yes no : Circuit model ctx ctx)
    (environment : model.Environment) (Reference : Register)
    {H : Type} [Fintype H] (state : State ctx Reference (model.HiddenState × H))
    (fixed : ∀ row, 0 < (state.block row).mass → (row.1.read input).toBool = false)
    (good : no.Path → Prop) (chosen : PositivePath no environment state good) :
    PositivePath (Circuit.ifBit input yes no) environment state (fun path =>
      match path with
      | .inl _ => False
      | .inr selected => good selected) := by
  intro row positive
  rw [fixedBit_execution input yes no environment Reference state false fixed] at positive
  let update (record : model.HiddenState × (H × no.Path)) :
      model.HiddenState × (H × (yes.Path ⊕ no.Path)) :=
    (record.1, (record.2.1, .inr record.2.2))
  let after := no.execute environment Reference state
  change 0 < ((after.mapHistory update).block row).mass at positive
  obtain ⟨actual, equal, live⟩ :=
    (Circuit.switch_mapHistory_positive after update row).mp positive
  have same : Sum.inr actual.2.2.2 = row.2.2.2 := congrArg (fun entry => entry.2.2.2) equal
  rw [← same]
  exact chosen actual live

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
