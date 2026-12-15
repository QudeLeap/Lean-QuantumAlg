/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Components.Classical.TerminalDecode.Circuit
import all QuantumAlg.Components.Classical.TerminalDecode.Retained.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Retained.Composition
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.Store

/-! # Actual retained decoder record and borrowed source reads -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime

open ClassicalAlgorithms.TerminalDecode
open ClassicalRoutines.TerminalDecode
open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private def inputs (width : Nat) (order : BitOrder) : List (CInputRef (Post width) .bit) :=
  List.ofFn (fun index => .bitsGet (retainedSource width) (sourceIndex order index))

private def armStep (width : Nat) (order : BitOrder) (store : Store (Post width)) :
    Store (Post width) × (arm width order).Path :=
  foldStep (model := model) (output width) (inputs width order) store

private def retained (width : Nat) (store : Store (Pre width)) : Store (Post width) :=
  store.pushRetained Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width))

private def routeStep (width : Nat) (store : Store (Post width)) :
    Store (Post width) × (route width).Path :=
  Circuit.ifBitStoreRecord (model := model) (ctx := Post width) (retainedFlag width)
    (arm width .bigEndian) (arm width .littleEndian)
    (armStep width .bigEndian) (armStep width .littleEndian) store

/-- The concrete circuit record retains the entire paid selected child path. -/
def step (width : Nat) (store : Store (Pre width)) : Store (Post width) × (code width).Path :=
  let result := routeStep width (retained width store)
  (result.1, ((), result.2))

private lemma arm_execute (width : Nat) (order : BitOrder) {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Post width) Reference (model.HiddenState × History)) :
    (arm width order).execute environment Reference state = state.mapClassical (fun entry =>
      let result := armStep width order entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact terminalDecode_fold_execute (model := model) (ctx := Post width) (output width)
    (inputs width order) Reference state

private lemma route_execute (width : Nat) {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Post width) Reference (model.HiddenState × History)) :
    (route width).execute environment Reference state = state.mapClassical (fun entry =>
      let result := routeStep width entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_ifBitStoreRecord (model := model) (ctx := Post width) (retainedFlag width)
    (arm width .bigEndian) (arm width .littleEndian) environment
    (armStep width .bigEndian) (armStep width .littleEndian)
    (fun ref _ _ initial => arm_execute width .bigEndian ref initial)
    (fun ref _ _ initial => arm_execute width .littleEndian ref initial) Reference state

private lemma mapDecision {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (update : C → D) (left right : DecidableEq D) :
    @ExecutionState.mapClassical C D _ _ R left state update =
      @ExecutionState.mapClassical C D _ _ R right state update :=
  congrArg (fun decision => @ExecutionState.mapClassical C D _ _ R decision state update)
    (Subsingleton.elim _ _)

/-- The selected write is interpreted on the actual state with all reference correlations. -/
lemma code_execute (width : Nat) {environment : model.Environment}
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Pre width) Reference (model.HiddenState × History)) :
    (code width).execute environment Reference state = state.mapClassical (fun entry =>
      let result := step width entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_retain_seq_mapClassical (model := model) (Pre width) Standard.resultKey
    (.unsignedWord width) (Standard.resultFresh (RuntimeInput width)) (route width) environment
    (fun entry =>
      let result := routeStep width entry.1
      ((result.1, entry.2), result.2))
    (fun ref _ _ initial => route_execute width ref initial) Reference state).trans ?_
  exact mapDecision state _ _ _

private lemma retained_flag (width : Nat) (store : Store (Pre width)) :
    (retained width store).read (retainedFlag width) = store.read (flag width) :=
  Store.read_pushRetained_underRetained store Standard.resultKey (.unsignedWord width)
    (Standard.resultFresh (RuntimeInput width)) (flag width)

private lemma step_store (width : Nat) (store : Store (Pre width)) :
    (step width store).1 =
      (retainedStep (model := model) (Pre width) width
        (storedOrder (store.read (flag width)).toBool) (source width) Standard.resultKey
        (Standard.resultFresh (RuntimeInput width)) store).1 := by
  change (routeStep width (retained width store)).1 = _
  rw [routeStep, Circuit.ifBitStoreRecord_store, retained_flag]
  cases (store.read (flag width)).toBool <;> rfl

/-- The actual output decodes the original bit string using the original stored flag. -/
lemma step_result (width : Nat) (store : Store (Pre width)) :
    ((step width store).1.read (readOutput width)).toNat =
      (eval (decodeInput (storedOrder (store.read (flag width)).toBool)
        (store.read (source width)))).val := by
  rw [step_store]
  have actual := terminalDecode_retainedStep_read_output (model := model) (Pre width) width
    (storedOrder (store.read (flag width)).toBool) (source width) Standard.resultKey
    (Standard.resultFresh (RuntimeInput width)) store
  simpa only [terminalDecode_decodeOutput_val, readOutput] using congrArg Fin.val actual

/-- All original structural reads, including the bit order, survive the selected actual write. -/
lemma step_read_original (width : Nat) (store : Store (Pre width))
    {shape : CShape} (observed : CInputRef (Pre width) shape) :
    (step width store).1.read (observed.underRetained Standard.resultKey (.unsignedWord width)
      (Standard.resultFresh (RuntimeInput width))) = store.read observed := by
  rw [step_store]
  exact terminalDecode_retainedStep_read_original (model := model) (Pre width) width
    (storedOrder (store.read (flag width)).toBool) (source width) Standard.resultKey
    (Standard.resultFresh (RuntimeInput width)) store observed

end

end QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime
