/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Selected

/-!
# Initialized actual selection of a fixed quantum child

The tag is a supported classical fiber. Initial counter and test contents may
be arbitrary. The real initialization clears both, the existing linear chain
executes its fixed quantum child, and the real cleanup follows that complete
quantum output. Every native and child path remains in the actual History.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

lemma initialization_supported (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History] (target : Nat)
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read tag).toNat = target) :
    counterFixed (model := model) tag counter target 0
      ((initialization counter test).execute environment Reference state) := by
  intro result positive
  rw [initialization_execute] at positive
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry =>
        let record := initializationStep (model := model) counter test entry.1
        (record.1, (entry.2.1, (entry.2.2, record.2)))) result).mp positive
  have stored : (initializationStep (model := model) counter test original.1).1 = result.1 :=
    congrArg Prod.fst same
  rw [← stored, initialization_tag tag counter test separate,
    initialization_counter counter test separate.counter_test]
  exact ⟨fixed original supported, by
    simp only [CShape.Value.toNat, CShape.wordOfNat, Nat.zero_mod]⟩

/-- Complete actual native/quantum execution for a supported tag, without changing the Circuit. -/
lemma code_execute_selected (limit : Nat) (tag : CInputRef ctx (.unsignedWord width))
    (counter : CWriteRef ctx (.unsignedWord width)) (test : CWriteRef ctx .bit)
    (separate : Separate tag counter test) (fits : limit < 2 ^ width)
    (arms : Fin (limit + 1) → Circuit model ctx ctx false)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (target : Nat) (bounded : target ≤ limit)
    (state : State ctx Reference (model.HiddenState × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read tag).toNat = target) :
    (code limit tag counter test arms).execute environment Reference state =
      ((cleanup (model := model) counter test).execute environment Reference
        (selectedExecution tag counter test environment Reference target (List.ofFn arms) 0
          ((initialization (model := model) counter test).execute
            environment Reference state))).mapHistory (fun record =>
              (record.1, (record.2.1.1.1,
                (record.2.1.1.2, (record.2.1.2, record.2.2))))) := by
  have initial := initialization_supported tag counter test separate environment Reference
    target state fixed
  have selected := chain_execute_selected tag counter test separate environment Reference target
    (by omega) (List.ofFn arms) 0
    ((initialization (model := model) counter test).execute environment Reference state)
    initial (Nat.zero_le target) (by
      simp only [List.length_ofFn, Nat.sub_zero]
      omega)
  unfold code
  rw [Circuit.execute_seq, Circuit.execute_seq, selected, State.mapHistory_comp]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch
