/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Context.Embedding
import all QuantumAlg.Core.Execution.State.Coordinate.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Composition.Laws
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary

/-!
# Reassemble the actual full child record after a constant local unitary

The exact split, hidden/history rearrangements and join are those of circuit
embedding. The full frame Store and arbitrary reference are retained. This
state identity assumes no execution correctness theorem or output property.
-/

namespace QuantumAlg.ContextEmbedding

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {kind : ProblemKind} {localCtx caller : RuntimeCtx kind}
  {Hidden History Path : Type} [Fintype Hidden] [Fintype History] [Fintype Path]

/-- The original split and join retain the exact child record beside the untouched full frame. -/
lemma join_storeUnitary_record (placement : ContextEmbedding localCtx caller)
    (operator : Store localCtx → UnitaryOperator localCtx.register)
    (record : Store localCtx → Store localCtx × Path)
    (Reference : Register) (state : State caller Reference (Hidden × History)) :
    let localInput := (placement.split state).mapClassical (fun entry =>
      (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2))))
    placement.join
      (((localInput.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
        (1 : UnitaryOperator (Register.prod placement.frame.register Reference))).mapClassical
          (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))).mapClassical (fun entry =>
              (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2)))))) =
      (state.applyUnitary fun entry =>
        UnitaryOperator.reindex (placement.referenceBasis Reference).symm
          (UnitaryOperator.prodTensor (operator (placement.store entry.1).1)
            (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))).mapClassical
        (fun entry =>
          let pieces := placement.store entry.1
          let actual := record pieces.1
          (placement.store.symm (actual.1, pieces.2),
            (entry.2.1, (entry.2.2, actual.2)))) := by
  let labels (entry : Store caller × (Hidden × History)) :=
    let pieces := placement.store entry.1
    (pieces.1, (entry.2.1, (pieces.2, entry.2.2)))
  let update (entry : Store localCtx × (Hidden × (Store placement.frame × History))) :=
    let actual := record entry.1
    (placement.store.symm (actual.1, entry.2.2.1),
      (entry.2.1, (entry.2.2.2, actual.2)))
  let fullOperator (entry : Store localCtx × (Hidden × (Store placement.frame × History))) :=
    UnitaryOperator.prodTensor (operator entry.1)
    (1 : UnitaryOperator (Register.prod placement.frame.register Reference))
  have actual := ExecutionState.coordinate_storeUnitary_mapClassical state labels
    (placement.referenceBasis Reference) fullOperator update
  dsimp only [ContextEmbedding.split, ContextEmbedding.join]
  rw [ExecutionState.coordinate_reindex_mapClassical]
  simp only [ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  have mapEqual {C D : Type} [Fintype C] [Fintype D] {R : Register}
      {first second : DecidableEq D} {left right : ExecutionState C R}
      {before after : C → D} (states : left = right) (maps : before = after) :
      @ExecutionState.mapClassical C D _ _ R first left before =
        @ExecutionState.mapClassical C D _ _ R second right after := by
    cases states
    exact ExecutionState.executionState_mapClassical_congr left maps
  refine Eq.trans ?_ (actual.trans (ExecutionState.executionState_mapClassical_congr _ rfl))
  apply congrArg (fun current : ExecutionState (Store caller × (Hidden × (History × Path)))
      (Register.prod localCtx.register (Register.prod placement.frame.register Reference)) =>
    current.reindex (placement.referenceBasis Reference).symm)
  apply mapEqual ?_ rfl
  apply congrArg (fun current : ExecutionState
      (Store localCtx × (Hidden × (Store placement.frame × History)))
      (Register.prod localCtx.register (Register.prod placement.frame.register Reference)) =>
    current.applyUnitary fullOperator)
  apply congrArg (fun current : ExecutionState
      (Store localCtx × (Hidden × (Store placement.frame × History)))
      (Register.prod caller.register Reference) =>
    current.reindex (placement.referenceBasis Reference))
  exact ExecutionState.executionState_mapClassical_congr state rfl

/-- The original split and join retain the exact child record beside the untouched full frame. -/
lemma join_unitary_record (placement : ContextEmbedding localCtx caller)
    (operator : UnitaryOperator localCtx.register)
    (record : Store localCtx → Store localCtx × Path)
    (Reference : Register) (state : State caller Reference (Hidden × History)) :
    let localInput := (placement.split state).mapClassical (fun entry =>
      (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2))))
    placement.join
      (((localInput.applyUnitary fun _ => UnitaryOperator.prodTensor operator
        (1 : UnitaryOperator (Register.prod placement.frame.register Reference))).mapClassical
          (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))).mapClassical (fun entry =>
              (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2)))))) =
      (state.applyUnitary fun _ =>
        UnitaryOperator.reindex (placement.referenceBasis Reference).symm
          (UnitaryOperator.prodTensor operator
            (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))).mapClassical
        (fun entry =>
          let pieces := placement.store entry.1
          let actual := record pieces.1
          (placement.store.symm (actual.1, pieces.2),
            (entry.2.1, (entry.2.2, actual.2)))) :=
  join_storeUnitary_record placement (fun _ => operator) record Reference state

private lemma embedded_input_supported {model : ExecutionModel}
    {localCtx caller : RuntimeCtx model.kind} (placement : ContextEmbedding localCtx caller)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (property : Store localCtx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass →
      property ((placement.store entry.1).1)) :
    ∀ result, 0 < (((placement.split state).mapClassical (fun record =>
      (record.1, (record.2.2.1, (record.2.1, record.2.2.2))))).block result).mass →
      property result.1 := by
  intro result positive
  obtain ⟨splitEntry, same, splitPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff (placement.split state)
      (fun record => (record.1, (record.2.2.1, (record.2.1, record.2.2.2)))) result).mp positive
  have represented : placement.split state =
      (state.mapClassical (placement.record (model.HiddenState × History))).reindex
        (placement.referenceBasis Reference) := by
    unfold ContextEmbedding.split
    apply congrArg (fun initial : ExecutionState
        (Store localCtx × (Store placement.frame × (model.HiddenState × History)))
        (Register.prod caller.register Reference) =>
      initial.reindex (placement.referenceBasis Reference))
    exact ExecutionState.executionState_mapClassical_congr_decision state
      (placement.record (model.HiddenState × History))
      (placement.record (model.HiddenState × History)) (fun _ => rfl) _ _
  rw [represented, ExecutionState.reindex_block_mass] at splitPositive
  obtain ⟨original, splitSame, originalPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (placement.record (model.HiddenState × History)) splitEntry).mp splitPositive
  have localStore : (placement.store original.1).1 = splitEntry.1 :=
    congrArg Prod.fst splitSame
  have resultStore : splitEntry.1 = result.1 := congrArg Prod.fst same
  rw [← resultStore, ← localStore]
  exact supported original originalPositive

/-- A real embedded child with its exact unitary record contract retains the full caller state. -/
lemma unitary_record_execute {model : ExecutionModel}
    {localCtx caller : RuntimeCtx model.kind} (placement : ContextEmbedding localCtx caller)
    (body : Circuit model localCtx localCtx false)
    (actualRecord : Store localCtx → Store localCtx × body.Path)
    (actualOperator : Store localCtx → UnitaryOperator localCtx.register)
    (expected : UnitaryOperator localCtx.register)
    (environment : model.Environment)
    (bodyEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State localCtx Reference (model.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := actualRecord entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (same : ∀ entry, 0 < (state.block entry).mass →
      actualOperator ((placement.store entry.1).1) = expected) :
    (Circuit.embed (allowAllocation := false) placement body).execute
      environment Reference state =
      (state.applyUnitary fun _ =>
        UnitaryOperator.reindex (placement.referenceBasis Reference).symm
          (UnitaryOperator.prodTensor expected
            (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))).mapClassical
        (fun entry =>
          let pieces := placement.store entry.1
          let actual := actualRecord pieces.1
          (placement.store.symm (actual.1, pieces.2),
            (entry.2.1, (entry.2.2, actual.2)))) := by
  let localInput : State localCtx (Register.prod placement.frame.register Reference)
    (model.HiddenState × (Store placement.frame × History)) :=
    (placement.split state).mapClassical (fun record =>
      (record.1, (record.2.2.1, (record.2.1, record.2.2.2))))
  have operators := ExecutionState.applyUnitary_congr_on_positive localInput
    (fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
      (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))
    (fun _ => UnitaryOperator.prodTensor expected
      (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))
    (fun entry positive => congrArg
      (fun operator => UnitaryOperator.prodTensor operator
        (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))
      (embedded_input_supported (model := model) placement Reference state
        (fun store => actualOperator store = expected) same entry positive))
  have mapped := congrArg
    (fun current : State localCtx (Register.prod placement.frame.register Reference)
        (model.HiddenState × (Store placement.frame × History)) =>
      current.mapClassical (fun entry =>
        let actual := actualRecord entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2))))) operators
  have child := (bodyEquation (Register.prod placement.frame.register Reference) localInput).trans
    ((ExecutionState.executionState_mapClassical_congr _ rfl).trans mapped)
  have actual := Circuit.circuit_execute_embed (allowAllocation := false) placement body
    (environment := environment) Reference state
  have joined := actual.trans (congrArg
    (fun current : State localCtx (Register.prod placement.frame.register Reference)
        (model.HiddenState × ((Store placement.frame × History) × body.Path)) =>
      placement.join (current.mapClassical (fun record =>
        (record.1, (record.2.2.1.1,
          (record.2.1, (record.2.2.1.2, record.2.2.2))))))) child)
  exact joined.trans (join_unitary_record placement expected actualRecord Reference state)


section LiftUnitary

variable {kind : ProblemKind} {localCtx caller : RuntimeCtx kind}
    (placement : ContextEmbedding localCtx caller)

/-- Place the local operator on the caller and retain the actual resident frame. -/
def liftUnitary (operator : UnitaryOperator localCtx.register) : UnitaryOperator caller.register :=
  UnitaryOperator.reindex placement.basis.symm
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator placement.frame.register))

/-- The placed operator leaves the complete external reference fixed. -/
lemma liftUnitary_reference (operator : UnitaryOperator localCtx.register)
    (Reference : Register) :
    UnitaryOperator.reindex (placement.referenceBasis Reference).symm
        (UnitaryOperator.prodTensor operator
          (1 : UnitaryOperator (Register.prod placement.frame.register Reference))) =
      UnitaryOperator.prodTensor (placement.liftUnitary operator) (1 : UnitaryOperator Reference) :=
  by
    apply Subtype.ext
    funext row column
    rcases row with ⟨row, refRow⟩
    rcases column with ⟨column, refColumn⟩
    let first := placement.basis row
    let second := placement.basis column
    change (UnitaryOperator.prodTensor operator
      (1 : UnitaryOperator (Register.prod placement.frame.register Reference)))
      (first.1, (first.2, refRow)) (second.1, (second.2, refColumn)) =
      (UnitaryOperator.prodTensor (placement.liftUnitary operator)
        (1 : UnitaryOperator Reference)) (row, refRow) (column, refColumn)
    simp only [UnitaryOperator.prodTensor_apply]
    change operator first.1 second.1 *
        (1 : HilbertOperator (Register.prod placement.frame.register Reference))
          (first.2, refRow) (second.2, refColumn) =
      (operator first.1 second.1 * (1 : HilbertOperator placement.frame.register)
        first.2 second.2) * (1 : HilbertOperator Reference) refRow refColumn
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases frameEq : first.2 = second.2 <;> by_cases refEq : refRow = refColumn <;>
      simp [frameEq, refEq]

end LiftUnitary

section StoreUnitary

variable {model : ExecutionModel} {localCtx caller : RuntimeCtx model.kind}
    (placement : ContextEmbedding localCtx caller)

/-- The original embedded code acts by its actual local Store-selected operator. -/
lemma storeUnitary_record_execute {allocation : Bool}
    (body : Circuit model localCtx localCtx false)
    (record : Store localCtx → Store localCtx × body.Path)
    (operator : Store localCtx → UnitaryOperator localCtx.register)
    (environment : model.Environment)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State localCtx Reference (model.HiddenState × History)),
      body.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History)) :
    (Circuit.embed (allowAllocation := allocation) placement body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (placement.liftUnitary (operator (placement.store entry.1).1))
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let pieces := placement.store entry.1
          let actual := record pieces.1
          (placement.store.symm (actual.1, pieces.2), (entry.2.1, (entry.2.2, actual.2)))) := by
  let localInput : State localCtx (Register.prod placement.frame.register Reference)
    (model.HiddenState × (Store placement.frame × History)) :=
    (placement.split state).mapClassical (fun entry =>
      (entry.1, (entry.2.2.1, (entry.2.1, entry.2.2.2))))
  have child := equation (Register.prod placement.frame.register Reference) localInput
  have actual := Circuit.circuit_execute_embed (allowAllocation := allocation)
    placement body (environment := environment) Reference state
  have joined := actual.trans (congrArg
    (fun current : State localCtx (Register.prod placement.frame.register Reference)
        (model.HiddenState × ((Store placement.frame × History) × body.Path)) =>
      placement.join (current.mapClassical (fun entry =>
        (entry.1, (entry.2.2.1.1, (entry.2.1, (entry.2.2.1.2, entry.2.2.2))))))) child)
  have rejoined := join_storeUnitary_record placement operator record Reference state
  simp only [liftUnitary_reference] at rejoined
  refine joined.trans (Eq.trans ?_ rejoined)
  apply congrArg (fun current : State localCtx (Register.prod placement.frame.register Reference)
      (Store placement.frame × (model.HiddenState × (History × body.Path))) =>
    placement.join current)
  apply Circuit.pushforward_congr
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end StoreUnitary

end

end QuantumAlg.ContextEmbedding
