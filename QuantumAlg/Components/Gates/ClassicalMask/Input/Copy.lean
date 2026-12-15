/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Input
public import QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Classical.Model.BitWord.Placement
import all QuantumAlg.Core.Execution.Classical.Composition
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Invariant

/-!
# Actual native copies before a parallel mask

The fixed sequence copies the supplied structural bit operands into the supplied
real writable cells. Its record is the existing chronological range record.
The complete execution equation retains the arbitrary reference, persistent
service state, prior history, native output paths and every input block's mass.

Distinct destination keys and separation from source supports are internal
placement facts. In the allocated adapter they come from the actual allocator's
distinctness and transport separation; correct destination values are proved
here and are not initial-state assumptions. Width zero uses the same empty range.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

attribute [local instance] Classical.decEq

variable (gates : GateModel) (oracles : OracleModel) (services : ClassicalOracleModel)
  {ctx : RuntimeCtx .quantum} {width : Nat}

/-- The real copy result and its actual Boolean native output path. -/
public def copyLeafStep (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit)
    (store : Store ctx) : Store ctx × (copyLeaf gates oracles services input output).Path :=
  (store.applyOp (copyInputOp input output), store.read input)

/-- An allocation-free native copy preserves the full external-reference and service record. -/
public lemma maskCopyLeaf_execute (input : CInputRef ctx .bit) (output : CWriteRef ctx .bit)
    (environment : (ExecutionModel.quantum gates oracles BitWord.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (copyLeaf gates oracles services input output).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := copyLeafStep gates oracles services input output entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact (Circuit.execute_classical_mapClassical
    (allowAllocation := false) (model := .quantum gates oracles BitWord.model services)
    environment (BitWord.application (copyInputOp input output)) (copyInputOp input output).eval
    (BitWord.bitWord_application_evaluate (copyInputOp input output)) Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

/-- One paid native copy per requested position, with no intermediate packed word. -/
public def copyInputs (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit) :
    Circuit (.quantum gates oracles BitWord.model services) ctx ctx false :=
  Circuit.forRange width fun index => copyLeaf gates oracles services (inputs index) (outputs index)

/-- The real chronological copy record supplies each next copy with its predecessor's store. -/
public def copyInputsStep (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit) :
    Store ctx → Store ctx × (copyInputs gates oracles services inputs outputs).Path :=
  Circuit.forRangeStoreRecord width
    (fun index => copyLeaf gates oracles services (inputs index) (outputs index))
    (fun index => copyLeafStep gates oracles services (inputs index) (outputs index))

/-- The complete fixed copy range retains every original joint quantum block and actual path. -/
public lemma maskCopies_execute (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (environment : (ExecutionModel.quantum gates oracles BitWord.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (copyInputs gates oracles services inputs outputs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := copyInputsStep gates oracles services inputs outputs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_forRangeStoreRecord width
    (fun index => copyLeaf gates oracles services (inputs index) (outputs index)) environment
    (fun index => copyLeafStep gates oracles services (inputs index) (outputs index))
    (fun index reference {_} _ current =>
      maskCopyLeaf_execute gates oracles services (inputs index) (outputs index)
        environment reference current) Reference state

/-- Paid copies establish every output value and preserve the complete family of source reads. -/
public lemma maskCopies_values (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit)
    (distinct : Function.Injective (fun index => (outputs index).key))
    (separate : ∀ written observed, (outputs written).key ∉ (inputs observed).storageKeys)
    (store : Store ctx) :
    (∀ index,
      ((copyInputsStep gates oracles services inputs outputs store).1.read
        (.storage (outputs index).toCStorageRef)) = store.read (inputs index)) ∧
    (∀ index, (copyInputsStep gates oracles services inputs outputs store).1.read
      (inputs index) = store.read (inputs index)) := by
  have result := Circuit.forRangeStoreRecord_invariant width
    (fun index => copyLeaf gates oracles services (inputs index) (outputs index))
    (fun index => copyLeafStep gates oracles services (inputs index) (outputs index))
    (fun completed current =>
      (∀ index : Fin width, index.val < completed →
        current.read (.storage (outputs index).toCStorageRef) = store.read (inputs index)) ∧
      (∀ index : Fin width, current.read (inputs index) = store.read (inputs index)))
    (by
      intro index current established
      change
        (∀ observed : Fin width, observed.val < index.val + 1 →
          (current.applyOp (copyInputOp (inputs index) (outputs index))).read
            (.storage (outputs observed).toCStorageRef) = store.read (inputs observed)) ∧
        (∀ observed : Fin width,
          (current.applyOp (copyInputOp (inputs index) (outputs index))).read
            (inputs observed) = store.read (inputs observed))
      constructor
      · intro observed earlier
        by_cases same : observed = index
        · subst observed
          exact (copyInputOp_reads_source (inputs index) (outputs index) current).trans
            (established.2 index)
        · have previous : observed.val < index.val := by
            have different : observed.val ≠ index.val := fun equal => same (Fin.ext equal)
            omega
          refine (copyInputOp_preserves_read (inputs index) (outputs index)
            (.storage (outputs observed).toCStorageRef) ?_ current).trans
              (established.1 observed previous)
          change (outputs index).key ∉ [(outputs observed).key]
          intro member
          exact same (distinct (List.mem_singleton.mp member)).symm
      · intro observed
        exact (copyInputOp_preserves_read (inputs index) (outputs index)
          (inputs observed) (separate index observed) current).trans (established.2 observed))
    store ⟨fun index impossible => (Nat.not_lt_zero index.val impossible).elim, fun _ => rfl⟩
  exact ⟨fun index => result.1 index index.isLt, result.2⟩

/-- Any caller or spectator read outside the destination keys survives the actual copy range. -/
public lemma maskCopies_preserves_read (inputs : Fin width → CInputRef ctx .bit)
    (outputs : Fin width → CWriteRef ctx .bit) {shape : CShape}
    (observed : CInputRef ctx shape)
    (separate : ∀ index, (outputs index).key ∉ observed.storageKeys) (store : Store ctx) :
    (copyInputsStep gates oracles services inputs outputs store).1.read observed =
      store.read observed := by
  exact Circuit.forRangeStoreRecord_invariant width
    (fun index => copyLeaf gates oracles services (inputs index) (outputs index))
    (fun index => copyLeafStep gates oracles services (inputs index) (outputs index))
    (fun _ current => current.read observed = store.read observed)
    (fun index current established =>
      (copyInputOp_preserves_read (inputs index) (outputs index) observed
        (separate index) current).trans established) store rfl

end

end QuantumAlg.Gate.ClassicalMask
