/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Constants

/-!
# Actual paid temporary negative constants for the original Fold and output correction

The same real unsigned-word cell is decremented and complemented before a
negative-offset native phase, then complemented and incremented after it.
Every classical result remains in the chronological path. No mathematical
constant chooses instructions, and no positive adder replaces a negative one.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants.Negative

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The real in-place native decrement, before complementing the positive stored constant. -/
def decrementOp (slot : CWriteRef ctx (.unsignedWord width)) :=
  ClassicalOp.wordUnary .decrement width ctx (readWord slot) slot

/-- The existing native fixed-width complement on the same actual cell. -/
def complementOp (slot : CWriteRef ctx (.unsignedWord width)) :=
  ClassicalOp.wordUnary .complement width ctx (readWord slot) slot

private lemma decrement_value (slot : CWriteRef ctx (.unsignedWord width)) (store : Store ctx)
    (positive : 0 < (store.read (readWord slot)).toNat) :
    ((store.applyOp (decrementOp slot)).read (readWord slot)).toNat =
      (store.read (readWord slot)).toNat - 1 := by
  change ((store.applyOp (decrementOp slot)).read
    (.storage (decrementOp slot).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  change (((store.read (readWord slot)).toNat + 2 ^ width -
    (1 % 2 ^ width)) % 2 ^ width) = _
  have bound := (store.read (readWord slot)).toNat_lt
  have oneFits : 1 < 2 ^ width := by omega
  rw [Nat.mod_eq_of_lt oneFits]
  have shifted : (store.read (readWord slot)).toNat + 2 ^ width - 1 =
      ((store.read (readWord slot)).toNat - 1) + 2 ^ width := by omega
  rw [shifted, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma complement_value (slot : CWriteRef ctx (.unsignedWord width))
    (store : Store ctx) :
    ((store.applyOp (complementOp slot)).read (readWord slot)).toNat =
      2 ^ width - 1 - (store.read (readWord slot)).toNat := by
  change ((store.applyOp (complementOp slot)).read
    (.storage (complementOp slot).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  change (2 ^ width - 1 - (store.read (readWord slot)).toNat) % 2 ^ width = _
  have powerPositive := Nat.two_pow_pos width
  exact Nat.mod_eq_of_lt (by omega)

variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}

/-- Two real paid operations produce the negative representative in the original common slot. -/
def negateCode (slot : CWriteRef caller (.unsignedWord width)) (allowAllocation : Bool := true) :
    Circuit model caller caller allowAllocation :=
  .seq (Native.leaf (decrementOp slot)) (Native.leaf (complementOp slot))

/-- Two further paid operations restore the positive representative after its native consumer. -/
def restoreCode (slot : CWriteRef caller (.unsignedWord width)) (allowAllocation : Bool := true) :
    Circuit model caller caller allowAllocation :=
  .seq (Native.leaf (complementOp slot)) (Native.leaf (incrementOp slot))

/-- A real native negative-offset consumer runs between the four new paid operations. -/
def aroundCode (slot : CWriteRef caller (.unsignedWord width))
    (native : Circuit model caller caller false) : Circuit model caller caller false :=
  .seq (negateCode slot false) (.seq native (restoreCode slot false))

/-- Keep both genuine negate outputs on the actual intermediate Store. -/
def negateStep (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    (allowAllocation : Bool := true) :
    Store caller × (negateCode (model := model) slot allowAllocation).Path :=
  let first := Native.step (model := model) (allowAllocation := allowAllocation)
    (decrementOp slot) store
  let second := Native.step (model := model) (allowAllocation := allowAllocation)
    (complementOp slot) first.1
  (second.1, (first.2, second.2))

/-- Keep both genuine restoring outputs on the actual Store after the native phase. -/
def restoreStep (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    (allowAllocation : Bool := true) :
    Store caller × (restoreCode (model := model) slot allowAllocation).Path :=
  let first := Native.step (model := model) (allowAllocation := allowAllocation)
    (complementOp slot) store
  let second := Native.step (model := model) (allowAllocation := allowAllocation)
    (incrementOp slot) first.1
  (second.1, (first.2, second.2))

/-- The exact new negative representative follows from the actual positive cell read. -/
lemma negate_value (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    (positive : 0 < (store.read (readWord slot)).toNat) (allowAllocation : Bool := true) :
    (((negateStep (model := model) slot store allowAllocation).1).read (readWord slot)).toNat =
      2 ^ width - (store.read (readWord slot)).toNat := by
  change (((store.applyOp (decrementOp slot)).applyOp (complementOp slot)).read
    (readWord slot)).toNat = _
  rw [complement_value, decrement_value slot store positive]
  have bound := (store.read (readWord slot)).toNat_lt
  omega

/-- Both negative-stage writes preserve every real structural read outside their actual slot. -/
lemma negate_frame (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    {shape : CShape} (observed : CInputRef caller shape)
    (separate : slot.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    ((negateStep (model := model) slot store allowAllocation).1).read observed =
      store.read observed := by
  change ((store.applyOp (decrementOp slot)).applyOp (complementOp slot)).read observed = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate]

/-- The two restoring writes likewise preserve original p and all other separated caller data. -/
lemma restore_frame (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    {shape : CShape} (observed : CInputRef caller shape)
    (separate : slot.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    ((restoreStep (model := model) slot store allowAllocation).1).read observed =
      store.read observed := by
  change ((store.applyOp (complementOp slot)).applyOp (incrementOp slot)).read observed = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate]

/-- Original stored p actually supplies the temporary negative p+1 after the four paid
preparation operations; no initialized or precomputed constant is a caller premise. -/
lemma negate_prepared_plus {capacity : Nat} (refs : Refs caller capacity)
    (separate : Separate refs) (store : Store caller) (allowAllocation : Bool := true) :
    (((negateStep (model := model) refs.plus
        (prepareStep (model := model) refs store allowAllocation).1 allowAllocation).1).read
          (readWord refs.plus)).toNat =
      2 ^ (capacity + 3) - ((store.read refs.input).toNat + 1) := by
  have value := (prepare_values (model := model) refs separate store allowAllocation).1
  have positive : 0 < ((prepareStep (model := model) refs store allowAllocation).1.read
      (readWord refs.plus)).toNat := by rw [value]; omega
  exact (negate_value refs.plus _ positive allowAllocation).trans
    (congrArg (fun current => 2 ^ (capacity + 3) - current) value)

/-- The actual half slot supplies the temporary negative floor(p/2)+1 at its genuine next Store. -/
lemma negate_prepared_half {capacity : Nat} (refs : Refs caller capacity)
    (separate : Separate refs) (store : Store caller) (allowAllocation : Bool := true) :
    (((negateStep (model := model) refs.half
        (prepareStep (model := model) refs store allowAllocation).1 allowAllocation).1).read
          (readWord refs.half)).toNat =
      2 ^ (capacity + 3) - ((store.read refs.input).toNat / 2 + 1) := by
  have value := (prepare_values (model := model) refs separate store allowAllocation).2
  have positive : 0 < ((prepareStep (model := model) refs store allowAllocation).1.read
      (readWord refs.half)).toNat := by rw [value]; omega
  exact (negate_value refs.half _ positive allowAllocation).trans
    (congrArg (fun current => 2 ^ (capacity + 3) - current) value)

/-- The real complement/increment restores the original positive value after a retained
negative-value native phase. The incoming Store here is the phase's actual output. -/
lemma restore_value (slot : CWriteRef caller (.unsignedWord width)) (store : Store caller)
    (value : Nat) (positive : 0 < value) (fits : value < 2 ^ width)
    (read : (store.read (readWord slot)).toNat = 2 ^ width - value)
    (allowAllocation : Bool := true) :
    (((restoreStep (model := model) slot store allowAllocation).1).read (readWord slot)).toNat =
      value := by
  change (((store.applyOp (complementOp slot)).applyOp (incrementOp slot)).read
    (.storage (incrementOp slot).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  change (((store.applyOp (complementOp slot)).read (readWord slot)).toNat + 1) %
    2 ^ width = _
  rw [complement_value, read]
  have restored : 2 ^ width - 1 - (2 ^ width - value) + 1 = value := by omega
  rw [restored, Nat.mod_eq_of_lt fits]

/-- The actual four paid instructions restore the slot, retaining all four output paths. -/
lemma restore_after_negate_value (slot : CWriteRef caller (.unsignedWord width))
    (store : Store caller) (positive : 0 < (store.read (readWord slot)).toNat)
    (allowAllocation : Bool := true) :
    (((restoreStep (model := model) slot (negateStep (model := model) slot store
        allowAllocation).1 allowAllocation).1).read (readWord slot)).toNat =
      (store.read (readWord slot)).toNat :=
  restore_value slot _ _ positive (store.read (readWord slot)).toNat_lt
    (negate_value slot store positive allowAllocation) allowAllocation

/-- Complete CQ execution retains all old hidden/reference/history correlations and both new
classical outputs, for either actual allocation index. -/
lemma negate_execute (slot : CWriteRef caller (.unsignedWord width))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (negateCode (model := model) slot allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := negateStep (model := model) slot entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [negateCode, negateStep, Circuit.execute_seq, Native.leaf_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Restoration is two fresh forward classical operations, retaining both new outcomes. -/
lemma restore_execute (slot : CWriteRef caller (.unsignedWord width))
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (restoreCode (model := model) slot allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := restoreStep (model := model) slot entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [restoreCode, restoreStep, Circuit.execute_seq, Native.leaf_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual fixed native consumer receives the genuinely mutated Store. All four new
classical results, its own complete path and every old CQ correlation remain chronological. -/
lemma around_execute (slot : CWriteRef caller (.unsignedWord width))
    (native : Circuit model caller caller false) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History)) :
    (aroundCode slot native).execute environment Reference state =
      State.mapHistory ((native.execute environment Reference
        (state.mapClassical (fun entry =>
          let actual := negateStep (model := model) slot entry.1 false
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))))).mapClassical (fun entry =>
            let actual := restoreStep (model := model) slot entry.1 false
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))) (fun history =>
              (history.1, (history.2.1.1.1,
                (history.2.1.1.2, (history.2.1.2, history.2.2))))) := by
  simp only [aroundCode, Circuit.execute_seq, negate_execute, restore_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Negation pays the original width-bearing decrement and complement on every complete path. -/
lemma negate_eventTrace (slot : CWriteRef caller (.unsignedWord width)) (allowAllocation : Bool)
    (path : (negateCode (model := model) slot allowAllocation).Path) :
    (negateCode (model := model) slot allowAllocation).eventTrace path =
      [.classicalOperation
          (BitWord.selectedCoordinate (execution := model) (decrementOp slot).label),
        .classicalOperation
          (BitWord.selectedCoordinate (execution := model) (complementOp slot).label)] := by
  change (Native.leaf (decrementOp slot)).eventTrace path.1 ++
    (Native.leaf (complementOp slot)).eventTrace path.2 = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace]
  rfl

/-- Both restoring operations stay paid even for an inactive quantum caller. -/
lemma restore_eventTrace (slot : CWriteRef caller (.unsignedWord width)) (allowAllocation : Bool)
    (path : (restoreCode (model := model) slot allowAllocation).Path) :
    (restoreCode (model := model) slot allowAllocation).eventTrace path =
      [.classicalOperation
          (BitWord.selectedCoordinate (execution := model) (complementOp slot).label),
        .classicalOperation
          (BitWord.selectedCoordinate (execution := model) (incrementOp slot).label)] := by
  change (Native.leaf (complementOp slot)).eventTrace path.1 ++
    (Native.leaf (incrementOp slot)).eventTrace path.2 = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace]
  rfl

/-- No inactive-control or zero-valued path can omit the real four-operation perimeter. -/
lemma around_eventTrace_length (slot : CWriteRef caller (.unsignedWord width))
    (native : Circuit model caller caller false) (path : (aroundCode slot native).Path) :
    ((aroundCode slot native).eventTrace path).length =
      2 + (native.eventTrace path.2.1).length + 2 := by
  change ((negateCode slot false).eventTrace path.1 ++
    (native.eventTrace path.2.1 ++ (restoreCode slot false).eventTrace path.2.2)).length = _
  rw [negate_eventTrace, restore_eventTrace, List.length_append, List.length_append]
  simp only [List.length_cons, List.length_nil]
  omega

end

end Inversion.Runtime.Constants.Negative

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
