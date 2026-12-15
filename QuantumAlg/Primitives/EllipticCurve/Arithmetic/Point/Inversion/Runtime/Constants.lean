/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Circuit
import all QuantumAlg.Components.Classical.CounterDispatch.Readout
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Paid runtime EEA constants in two genuine common-width caller cells

Every fixed width arm reads the same actual C+3-bit cells. Preparation
overwrites arbitrary old contents using four actual native operations; the
half copy precedes either increment. Cleanup is two further actual native
clears. Allocation and lifetime of these two cells belong to the enclosing
runtime bank, and are not supplied by this no-allocation fragment.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Constants

noncomputable section

open Execution ClassicalRoutines.CounterDispatch

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- Actual writable common-width storage, rather than per-arm fictitious resized references. -/
structure Refs {kind : ProblemKind} (ctx : RuntimeCtx kind) (capacity : Nat) where
  input : CInputRef ctx (.unsignedWord capacity)
  plus : CWriteRef ctx (.unsignedWord (capacity + 3))
  half : CWriteRef ctx (.unsignedWord (capacity + 3))

/-- Real separation of the two outputs and the original structural readable p reference. -/
structure Separate {kind : ProblemKind} {ctx : RuntimeCtx kind} {capacity : Nat}
    (refs : Refs ctx capacity) : Prop where
  plus_ne_half : refs.plus.key ≠ refs.half.key
  input_avoids_plus : refs.plus.key ∉ refs.input.storageKeys
  input_avoids_half : refs.half.key ∉ refs.input.storageKeys

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {capacity : Nat}

/-- Copy the original p into the actual wider plus cell. -/
def resizeOp (refs : Refs ctx capacity) :=
  ClassicalOp.wordResize capacity (capacity + 3) ctx refs.input refs.plus

/-- Read the copied p before its increment and write its floor half to the second real cell. -/
def halfOp (refs : Refs ctx capacity) :=
  ClassicalOp.wordUnary .shiftRight (capacity + 3) ctx (readWord refs.plus) refs.half

/-- Increment the actual widened p copy once. -/
def plusOp (refs : Refs ctx capacity) := incrementOp refs.plus

/-- Increment the actual floor-half copy once. -/
def halfPlusOp (refs : Refs ctx capacity) := incrementOp refs.half

private lemma read_other {input output : CShape} {observedWidth : Nat} (store : Store ctx)
    (op : ClassicalOp input output ctx ctx)
    (other : CWriteRef ctx (.unsignedWord observedWidth))
    (different : op.outputRef.key ≠ other.key) :
    (store.applyOp op).read (readWord other) = store.read (readWord other) :=
  Store.read_applyOp_of_not_mem_storageKeys store op (readWord other)
    (by simpa only [readWord, CInputRef.storageKeys, List.mem_singleton] using different)

variable {model : ExecutionModel} [BitWord.Selected model] {caller : RuntimeCtx model.kind}

/-- The same four paid leaves are fixed independently of p, m and all mathematical witnesses. -/
def prepare (refs : Refs caller capacity) (allowAllocation : Bool := true) :
    Circuit model caller caller allowAllocation :=
  .seq (Native.leaf (resizeOp refs))
    (.seq (Native.leaf (halfOp refs))
      (.seq (Native.leaf (plusOp refs)) (Native.leaf (halfPlusOp refs))))

/-- The exact four genuine output paths are retained with the actual intermediate Stores. -/
def prepareStep (refs : Refs caller capacity) (store : Store caller)
    (allowAllocation : Bool := true) :
    Store caller × (prepare (model := model) refs allowAllocation).Path :=
  let first := Native.step (model := model) (allowAllocation := allowAllocation)
    (resizeOp refs) store
  let second := Native.step (model := model) (allowAllocation := allowAllocation)
    (halfOp refs) first.1
  let third := Native.step (model := model) (allowAllocation := allowAllocation)
    (plusOp refs) second.1
  let fourth := Native.step (model := model) (allowAllocation := allowAllocation)
    (halfPlusOp refs) third.1
  (fourth.1, (first.2, (second.2, (third.2, fourth.2))))

/-- Both actual cells are explicitly cleared after their final consumer. -/
def cleanup (refs : Refs caller capacity) (allowAllocation : Bool := true) :
    Circuit model caller caller allowAllocation :=
  .seq (Native.leaf (clearWordOp refs.half)) (Native.leaf (clearWordOp refs.plus))

/-- The two new cleanup outcomes are retained; cleanup does not reverse preparation history. -/
def cleanupStep (refs : Refs caller capacity) (store : Store caller)
    (allowAllocation : Bool := true) :
    Store caller × (cleanup (model := model) refs allowAllocation).Path :=
  let first := Native.step (model := model) (allowAllocation := allowAllocation)
    (clearWordOp refs.half) store
  let second := Native.step (model := model) (allowAllocation := allowAllocation)
    (clearWordOp refs.plus) first.1
  (second.1, (first.2, second.2))

/-- Exact complete CQ execution retains every original hidden/reference/history correlation. -/
lemma prepare_execute (refs : Refs caller capacity) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (prepare (model := model) refs allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := prepareStep (model := model) refs entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [prepare, prepareStep, Circuit.execute_seq, Native.leaf_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The real clears act on an arbitrary complete CQ state after the final constant consumer. -/
lemma cleanup_execute (refs : Refs caller capacity) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (allowAllocation : Bool := true) :
    (cleanup (model := model) refs allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := cleanupStep (model := model) refs entry.1 allowAllocation
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [cleanup, cleanupStep, Circuit.execute_seq, Native.leaf_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every complete preparation path pays all four native operations with their real widths. -/
lemma prepare_eventTrace (refs : Refs caller capacity) (allowAllocation : Bool)
    (path : (prepare (model := model) refs allowAllocation).Path) :
    (prepare (model := model) refs allowAllocation).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model) (resizeOp refs).label),
        .classicalOperation (BitWord.selectedCoordinate (execution := model) (halfOp refs).label),
        .classicalOperation (BitWord.selectedCoordinate (execution := model) (plusOp refs).label),
        .classicalOperation
          (BitWord.selectedCoordinate (execution := model) (halfPlusOp refs).label)] := by
  change (Native.leaf (resizeOp refs)).eventTrace path.1 ++
    ((Native.leaf (halfOp refs)).eventTrace path.2.1 ++
      ((Native.leaf (plusOp refs)).eventTrace path.2.2.1 ++
        (Native.leaf (halfPlusOp refs)).eventTrace path.2.2.2)) = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace, Native.leaf_eventTrace,
    Native.leaf_eventTrace]
  rfl

/-- Cleanup pays both clears on every path, including inactive quantum controls. -/
lemma cleanup_eventTrace (refs : Refs caller capacity) (allowAllocation : Bool)
    (path : (cleanup (model := model) refs allowAllocation).Path) :
    (cleanup (model := model) refs allowAllocation).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model)
          (clearWordOp refs.half).label),
        .classicalOperation (BitWord.selectedCoordinate (execution := model)
          (clearWordOp refs.plus).label)] := by
  change (Native.leaf (clearWordOp refs.half)).eventTrace path.1 ++
    (Native.leaf (clearWordOp refs.plus)).eventTrace path.2 = _
  rw [Native.leaf_eventTrace, Native.leaf_eventTrace]
  rfl

/-- The source survives all four real writes, for arbitrary initial values of both outputs. -/
lemma prepare_input (refs : Refs caller capacity) (separate : Separate refs)
    (store : Store caller) (allowAllocation : Bool := true) :
    ((prepareStep (model := model) refs store allowAllocation).1).read refs.input =
      store.read refs.input := by
  unfold prepareStep
  dsimp only [Native.step, BitWord.instructionStep]
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_half,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_plus,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_half,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_plus]

/-- Both paid clears retain the still-readable original p after the actual final consumer. -/
lemma cleanup_input (refs : Refs caller capacity) (separate : Separate refs)
    (store : Store caller) (allowAllocation : Bool := true) :
    ((cleanupStep (model := model) refs store allowAllocation).1).read refs.input =
      store.read refs.input := by
  change ((store.applyOp (clearWordOp refs.half)).applyOp (clearWordOp refs.plus)).read
    refs.input = _
  rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_plus,
    Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate.input_avoids_half]

/-- Actual writable cells are zero after their genuine cleanup, without a clean-input premise. -/
lemma cleanup_zero (refs : Refs caller capacity) (separate : Separate refs)
    (store : Store caller) (allowAllocation : Bool := true) :
    ((cleanupStep (model := model) refs store allowAllocation).1).read (readWord refs.plus) =
        CShape.wordOfNat (capacity + 3) 0 ∧
      ((cleanupStep (model := model) refs store allowAllocation).1).read (readWord refs.half) =
        CShape.wordOfNat (capacity + 3) 0 := by
  change ((store.applyOp (clearWordOp refs.half)).applyOp (clearWordOp refs.plus)).read
      (readWord refs.plus) = _ ∧
    ((store.applyOp (clearWordOp refs.half)).applyOp (clearWordOp refs.plus)).read
      (readWord refs.half) = _
  constructor
  · exact clearWord_read refs.plus _
  · rw [read_other _ (clearWordOp refs.plus) refs.half separate.plus_ne_half]
    exact clearWord_read refs.half store

private lemma enlarged_bound (value : Nat) (fits : value < 2 ^ capacity) :
    value + 1 < 2 ^ (capacity + 3) := by
  have positive := Nat.two_pow_pos capacity
  rw [Nat.pow_add]
  norm_num
  omega

/-- Both derived mathematical constants follow from the actual source's type bound, without
an initial-value or precomputed-constant premise. -/
lemma prepare_values (refs : Refs caller capacity) (separate : Separate refs)
    (store : Store caller) (allowAllocation : Bool := true) :
    (((prepareStep (model := model) refs store allowAllocation).1).read
        (readWord refs.plus)).toNat = (store.read refs.input).toNat + 1 ∧
      (((prepareStep (model := model) refs store allowAllocation).1).read
        (readWord refs.half)).toNat = (store.read refs.input).toNat / 2 + 1 := by
  let first := store.applyOp (resizeOp refs)
  let second := first.applyOp (halfOp refs)
  let third := second.applyOp (plusOp refs)
  have fits := (store.read refs.input).toNat_lt
  have enlarged := enlarged_bound _ fits
  have firstValue : (first.read (readWord refs.plus)).toNat =
      (store.read refs.input).toNat := by
    change ((store.applyOp (resizeOp refs)).read
      (.storage (resizeOp refs).outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    exact ClassicalOp.eval_wordResize_exact _ _ _ _ _ _ (by
      change (store.read refs.input).toNat < 2 ^ (capacity + 3)
      omega)
  have secondPlus : (second.read (readWord refs.plus)).toNat =
      (store.read refs.input).toNat := by
    rw [read_other first (halfOp refs) refs.plus (Ne.symm separate.plus_ne_half)]
    exact firstValue
  have secondHalf : (second.read (readWord refs.half)).toNat =
      (store.read refs.input).toNat / 2 := by
    change ((first.applyOp (halfOp refs)).read
      (.storage (halfOp refs).outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    change ((first.read (readWord refs.plus)).toNat / 2) % 2 ^ (capacity + 3) = _
    rw [firstValue, Nat.mod_eq_of_lt]
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have thirdPlus : (third.read (readWord refs.plus)).toNat =
      (store.read refs.input).toNat + 1 := by
    change ((second.applyOp (plusOp refs)).read
      (.storage (plusOp refs).outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    change ((second.read (readWord refs.plus)).toNat + 1) % 2 ^ (capacity + 3) = _
    rw [secondPlus, Nat.mod_eq_of_lt enlarged]
  have thirdHalf : (third.read (readWord refs.half)).toNat =
      (store.read refs.input).toNat / 2 := by
    rw [read_other second (plusOp refs) refs.half separate.plus_ne_half]
    exact secondHalf
  change (((third.applyOp (halfPlusOp refs)).read (readWord refs.plus)).toNat = _) ∧
    (((third.applyOp (halfPlusOp refs)).read (readWord refs.half)).toNat = _)
  constructor
  · rw [read_other third (halfPlusOp refs) refs.plus (Ne.symm separate.plus_ne_half)]
    exact thirdPlus
  · change ((third.applyOp (halfPlusOp refs)).read
      (.storage (halfPlusOp refs).outputRef.toCStorageRef)).toNat = _
    rw [Store.read_applyOp_output]
    change ((third.read (readWord refs.half)).toNat + 1) % 2 ^ (capacity + 3) = _
    rw [thirdHalf, Nat.mod_eq_of_lt]
    have := Nat.div_le_self (store.read refs.input).toNat 2
    omega

end

end Inversion.Runtime.Constants

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
