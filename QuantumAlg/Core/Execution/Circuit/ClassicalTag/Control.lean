/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.ClassicalTag.Primitive
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Control

/-!
# Complete reference-tag slices through actual control flow

Classical branches select their real input-store fibers before executing the
chosen child. Iteration passes the same persistent service state and records
each actual child path. Neither operation inspects or conditions the external
tag, and the old history remains present throughout.
-/

namespace QuantumAlg

noncomputable section

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

namespace Execution.State

/-- Selecting an actual store fiber retains precisely the same complete tag slices. -/
lemma decodeOracleTag_selectClassical {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference Tag : Register} {Hidden H Value : Type}
    [Fintype Hidden] [Fintype H] [DecidableEq Value]
    (state : State ctx (Tag.prod Reference) (Hidden × H))
    (read : Store ctx → Value) (value : Value) :
    decodeOracleTag (state.selectClassical (fun record => read record.1) value) =
      (decodeOracleTag state).selectClassical (fun record => read record.1) value := by
  apply ExecutionState.ext
  rintro ⟨store, hidden, history, tag⟩
  apply DensityOperator.ext
  ext row column
  rw [decodeOracleTag_entry]
  by_cases selected : read store = value
  · simp only [ExecutionState.selectClassical_block, selected, ite_true,
      decodeOracleTag_entry]
  · simp only [ExecutionState.selectClassical_block, selected, ite_false,
      DensityOperator.zero_matrix, Matrix.zero_apply]

/-- Relabeling an actual output path retains the separate original history and tag. -/
lemma decodeExecutionTag_mapPath {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference Tag : Register} {Hidden H Path Result : Type}
    [Fintype Hidden] [Fintype H] [Fintype Path] [Fintype Result]
    (state : State ctx (Tag.prod Reference) (Hidden × (H × Path))) (update : Path → Result) :
    decodeExecutionTag
        (state.mapHistory (fun record => (record.1, (record.2.1, update record.2.2)))) =
      (decodeExecutionTag state).mapHistory
        (fun record => (record.1, (record.2.1, update record.2.2))) := by
  simp only [decodeExecutionTag, decodeOracleTag, decodeReferenceTag_mapHistory,
    mapHistory_comp, Function.comp_def]
  rfl

end Execution.State

namespace Execution

/-- A proof-local view of one selected child result of the existing conditional interpreter. -/
private def tagConditionalRun {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register}
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    {H : Type} [Fintype H] (choice : Bool)
    (part : State pre Reference (Hidden × H)) :
    State post Reference (Hidden × (H × (LeftPath ⊕ RightPath))) :=
  match choice with
  | true => (first part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inl history.2.2)))
  | false => (second part).val.mapHistory
      (fun history => (history.1, (history.2.1, Sum.inr history.2.2)))

/-- The closed block equation binds the proof-local parts to the one actual interpreter. -/
private lemma conditionalPreserving_tag_block {kind : ProblemKind}
    {pre post : RuntimeCtx kind} {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    {Reference : Register} (read : Store pre → Bool)
    (first : Preserving Hidden pre post Reference LeftPath)
    (second : Preserving Hidden pre post Reference RightPath)
    {H : Type} [Fintype H] (state : State pre Reference (Hidden × H))
    (label : Store post × (Hidden × (H × (LeftPath ⊕ RightPath)))) :
    ((conditionalPreserving read first second state).val.block label).matrix =
      ∑ choice : Bool,
        ((tagConditionalRun first second choice
          (state.selectClassical (fun record => read record.1) choice)).block label).matrix := rfl

/-- A closed single-child bridge keeps tag decoding and complete path relabeling separate. -/
private lemma tagPreserving_mapPath {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden Path Result : Type} [Fintype Hidden] [Fintype Path] [Fintype Result]
    (read : Store pre → Bool) (choice : Bool)
    (body : (Reference : Register) → Preserving Hidden pre post Reference Path)
    (natural : ∀ {Reference Tag : Register} {H : Type} [Fintype H]
      (state : State pre (Tag.prod Reference) (Hidden × H)),
      (body Reference (State.decodeOracleTag state)).val =
        State.decodeExecutionTag (body (Tag.prod Reference) state).val)
    {Reference Tag : Register} {H : Type} [Fintype H]
    (state : State pre (Tag.prod Reference) (Hidden × H)) (update : Path → Result) :
    ((body Reference ((State.decodeOracleTag state).selectClassical
      (fun entry => read entry.1) choice)).val.mapHistory
        (fun record => (record.1, (record.2.1, update record.2.2)))) =
      State.decodeExecutionTag
        ((body (Tag.prod Reference)
          (state.selectClassical (fun entry => read entry.1) choice)).val.mapHistory
            (fun record => (record.1, (record.2.1, update record.2.2)))) := by
  have selectedNatural := natural
    (state.selectClassical (fun entry => read entry.1) choice)
  rw [State.decodeOracleTag_selectClassical state read choice] at selectedNatural
  have recorded := congrArg
    (fun current : State post Reference (Hidden × ((H × Tag.Index) × Path)) =>
      current.mapHistory (fun record => (record.1, (record.2.1, update record.2.2))))
    selectedNatural
  exact recorded.trans (State.decodeExecutionTag_mapPath
    (body (Tag.prod Reference)
      (state.selectClassical (fun entry => read entry.1) choice)).val update).symm

/-- A Boolean store partition preserves the complete tag and both child history types. -/
lemma conditionalPreserving_tagNatural {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden LeftPath RightPath : Type}
    [Fintype Hidden] [Fintype LeftPath] [Fintype RightPath]
    (read : Store pre → Bool)
    (first : (Reference : Register) → Preserving Hidden pre post Reference LeftPath)
    (second : (Reference : Register) → Preserving Hidden pre post Reference RightPath)
    (firstTag : ∀ {Reference Tag : Register} {H : Type} [Fintype H]
      (state : State pre (Tag.prod Reference) (Hidden × H)),
      (first Reference (State.decodeOracleTag state)).val =
        State.decodeExecutionTag (first (Tag.prod Reference) state).val)
    (secondTag : ∀ {Reference Tag : Register} {H : Type} [Fintype H]
      (state : State pre (Tag.prod Reference) (Hidden × H)),
      (second Reference (State.decodeOracleTag state)).val =
        State.decodeExecutionTag (second (Tag.prod Reference) state).val)
    {Reference Tag : Register} {H : Type} [Fintype H]
    (state : State pre (Tag.prod Reference) (Hidden × H)) :
    (conditionalPreserving read (first Reference) (second Reference)
      (State.decodeOracleTag state)).val =
      State.decodeExecutionTag
        (conditionalPreserving read (first (Tag.prod Reference))
          (second (Tag.prod Reference)) state).val := by
  have component (choice : Bool) :
      tagConditionalRun (first Reference) (second Reference) choice
          ((State.decodeOracleTag state).selectClassical
            (fun entry => read entry.1) choice) =
        State.decodeExecutionTag
          (tagConditionalRun (first (Tag.prod Reference)) (second (Tag.prod Reference)) choice
            (state.selectClassical (fun entry => read entry.1) choice)) := by
    cases choice with
    | false =>
        exact tagPreserving_mapPath read false second secondTag state
          (Sum.inr : RightPath → LeftPath ⊕ RightPath)
    | true =>
        exact tagPreserving_mapPath read true first firstTag state
          (Sum.inl : LeftPath → LeftPath ⊕ RightPath)
  apply ExecutionState.ext
  rintro ⟨store, hidden, ⟨history, tag⟩, path⟩
  apply DensityOperator.ext
  ext row column
  rw [conditionalPreserving_tag_block, State.decodeExecutionTag_entry,
    conditionalPreserving_tag_block]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro choice _
  have entry := congrArg
    (fun current : State post Reference
        (Hidden × ((H × Tag.Index) × (LeftPath ⊕ RightPath))) =>
      (current.block (store, (hidden, ((history, tag), path)))).matrix row column)
    (component choice)
  exact entry.trans (State.decodeExecutionTag_entry _
    store hidden history tag path row column)

end Execution

namespace Circuit

/-- Actual finite iteration retains every tag slice through the full dependent path vector. -/
lemma iterate_decodeReferenceTag
    {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
    (environment : model.Environment)
    (body : Circuit model ctx ctx allowAllocation)
    (natural : ∀ {Reference Tag : Register} {H : Type} [Fintype H]
      (state : State ctx (Tag.prod Reference) (model.HiddenState × H)),
      body.execute environment Reference (State.decodeOracleTag state) =
        State.decodeExecutionTag (body.execute environment (Tag.prod Reference) state))
    (count : Nat) {Reference Tag : Register} {H : Type} [Fintype H]
    (state : State ctx (Tag.prod Reference) (model.HiddenState × H)) :
    (Circuit.iterate count body).execute environment Reference (State.decodeOracleTag state) =
      State.decodeExecutionTag
        ((Circuit.iterate count body).execute environment (Tag.prod Reference) state) := by
  induction count generalizing H with
  | zero =>
      rw [execute_iterate_zero, execute_iterate_zero]
      simp only [State.decodeExecutionTag, State.decodeOracleTag,
        State.decodeReferenceTag_mapHistory, State.mapHistory_comp, Function.comp_def]
      rfl
  | succ count ih =>
      rw [execute_iterate_succ, natural state]
      simp only [State.decodeExecutionTag]
      rw [(Circuit.iterate count body).execute_mapHistory environment Reference
        (State.decodeOracleTag (body.execute environment (Tag.prod Reference) state))
        (State.tagOutcomeExchange H Tag.Index body.Path).symm]
      rw [ih (body.execute environment (Tag.prod Reference) state), execute_iterate_succ]
      have regroup := State.decodeOracleTag_mapHistory
        ((Circuit.iterate count body).execute environment (Tag.prod Reference)
          (body.execute environment (Tag.prod Reference) state))
        (fun history : (H × body.Path) × (Fin count → body.Path) =>
          (history.1.1, Fin.cons (α := fun _ : Fin (count + 1) => body.Path)
            history.1.2 history.2))
      rw [regroup]
      simp only [State.decodeExecutionTag, State.mapHistory_comp, State.tagOutcomeExchange,
        Function.comp_def, Equiv.coe_fn_symm_mk]

end Circuit

end

end QuantumAlg
