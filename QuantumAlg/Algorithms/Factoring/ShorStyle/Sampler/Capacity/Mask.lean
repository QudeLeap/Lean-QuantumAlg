/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Semantics
import all QuantumAlg.Components.Classical.BitWidth.Clog.Correctness
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Classical.Iteration

/-!
# The paid stored low-width mask for the original Shor sampler

Read the complete caller modulus and compute its exact ceiling logarithm.
Copy the stored result into the retired threshold cell and clear the mask.
Each fixed repetition reads the current comparison bit. The true arm appends
one to the mask and decrements the remaining count. The false arm is identity.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity.Mask

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Caller-supplied modulus, zero, and the actual writable width and mask scratch. -/
structure Refs (ctx : RuntimeCtx kind) (width : Nat) where
  modulus : CInputRef ctx (.unsignedWord (width + 1))
  zero : CInputRef ctx (.unsignedWord (width + 1))
  counter : CWriteRef ctx (.unsignedWord (width + 1))
  activeWidth : CWriteRef ctx (.unsignedWord (width + 1))
  flag : CWriteRef ctx .bit
  mask : CWriteRef ctx (.unsignedWord width)

/-- The actual zero and both updated words survive all intervening writes. -/
structure Separated (refs : Refs ctx width) : Prop where
  counterModulus : refs.counter.key ∉ refs.modulus.storageKeys
  widthModulus : refs.activeWidth.key ∉ refs.modulus.storageKeys
  flagModulus : refs.flag.key ∉ refs.modulus.storageKeys
  counterWidth : refs.counter.key ≠ refs.activeWidth.key
  flagWidth : refs.flag.key ≠ refs.activeWidth.key
  flagCounter : refs.flag.key ≠ refs.counter.key
  flagMask : refs.flag.key ≠ refs.mask.key
  counterMask : refs.counter.key ≠ refs.mask.key
  counterZero : refs.counter.key ∉ refs.zero.storageKeys
  widthZero : refs.activeWidth.key ∉ refs.zero.storageKeys
  flagZero : refs.flag.key ∉ refs.zero.storageKeys
  maskZero : refs.mask.key ∉ refs.zero.storageKeys


private abbrev readBack {shape : CShape} (target : CWriteRef ctx shape) :
    CInputRef ctx shape := .storage target.toCStorageRef

private def counterOp (refs : Refs ctx width) :=
  ClassicalOp.wordUnary .copy (width + 1) ctx (readBack refs.activeWidth) refs.counter

private def clearOp (refs : Refs ctx width) :=
  ClassicalOp.wordBinary .bitXor width ctx
    (.product (readBack refs.mask) (readBack refs.mask)) refs.mask

private def compareOp (refs : Refs ctx width) :=
  ClassicalOp.wordBinary .lessThan (width + 1) ctx
    (.product refs.zero (readBack refs.counter)) refs.flag

private def shiftOp (refs : Refs ctx width) :=
  ClassicalOp.wordUnary .shiftLeft width ctx (readBack refs.mask) refs.mask

private def appendOp (refs : Refs ctx width) :=
  ClassicalOp.wordUnary .increment width ctx (readBack refs.mask) refs.mask

private def decrementOp (refs : Refs ctx width) :=
  ClassicalOp.wordUnary .decrement (width + 1) ctx (readBack refs.counter) refs.counter

/-- Apply the actual stored mask to one decoded proposal at its native width. -/
def lowOp (mask : CInputRef ctx (.unsignedWord width))
    (candidate : CWriteRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .bitAnd width ctx (.product (readBack candidate) mask) candidate

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Pay the native ceiling-logarithm, countdown copy and mask clear before execution. -/
def initialization (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWidth.Clog.circuit width refs.modulus refs.counter refs.activeWidth refs.flag)
    (.seq (BitWord.instruction (counterOp refs)) (BitWord.instruction (clearOp refs)))

/-- The fixed positive-count arm appends one set bit and decrements the countdown. -/
def positiveArm (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (shiftOp refs))
    (.seq (BitWord.instruction (appendOp refs)) (BitWord.instruction (decrementOp refs)))

private def choose (refs : Refs ctx width) := Circuit.ifBit (readBack refs.flag)
  (positiveArm (model := model) refs) (.id ctx)

/-- One paid comparison chooses a fixed update or an empty child. -/
def round (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (compareOp refs))
    (choose refs)

/-- The actual mask program is determined by the public capacity and physical references. -/
def code (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (initialization refs) (.iterate width (round refs))

/-- Actual complete record of mask initialization. -/
def initializeStep (refs : Refs ctx width) (input : Store ctx) :
    Store ctx × (initialization (model := model) refs).Path :=
  let counted := BitWidth.Clog.circuitStep (model := model) width refs.modulus
    refs.counter refs.activeWidth refs.flag input
  let copied := BitWord.instructionStep (execution := model) (counterOp refs) counted.1
  let cleared := BitWord.instructionStep (execution := model) (clearOp refs) copied.1
  (cleared.1, (counted.2, (copied.2, cleared.2)))

/-- Actual complete record for the positive countdown arm. -/
def positiveStep (refs : Refs ctx width) (input : Store ctx) :
    Store ctx × (positiveArm (model := model) refs).Path :=
  let shifted := BitWord.instructionStep (execution := model) (shiftOp refs) input
  let appended := BitWord.instructionStep (execution := model) (appendOp refs) shifted.1
  let decremented := BitWord.instructionStep (execution := model) (decrementOp refs) appended.1
  (decremented.1, (shifted.2, (appended.2, decremented.2)))

private def chooseStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (choose (model := model) refs).Path :=
  if (store.read (readBack refs.flag)).toBool then
    let actual := positiveStep (model := model) refs store
    (actual.1, Sum.inl actual.2)
  else
    (store, Sum.inr ())

/-- Actual compared bit and complete sum path for one fixed iteration. -/
def roundStep (refs : Refs ctx width) (input : Store ctx) :
    Store ctx × (round (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (BitWord.instruction (execution := model) (compareOp refs))
    (choose (model := model) refs) (BitWord.instructionStep (execution := model) (compareOp refs))
    (chooseStep refs) input

/-- Actual final store and full chronological paths of all capacity iterations. -/
def step (refs : Refs ctx width) (input : Store ctx) : Store ctx × (code
    (model := model) refs).Path :=
  let initialized := initializeStep (model := model) refs input
  let update := fun store => (roundStep (model := model) refs store).1
  (update^[width] initialized.1, (initialized.2, fun (index : Fin width) =>
    (roundStep (model := model) refs (update^[index.val] initialized.1)).2))

variable {environment : model.Environment}

private lemma initialize_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (initialization (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := initializeStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord
    (BitWidth.Clog.circuit width refs.modulus refs.counter refs.activeWidth refs.flag)
    (.seq (BitWord.instruction (counterOp refs)) (BitWord.instruction (clearOp refs))) environment
    (BitWidth.Clog.circuitStep (model := model) width refs.modulus refs.counter
      refs.activeWidth refs.flag)
    (fun store =>
      let copy := BitWord.instructionStep (execution := model) (counterOp refs) store
      let clear := BitWord.instructionStep (execution := model) (clearOp refs) copy.1
      (clear.1, (copy.2, clear.2))) ?_ ?_ Reference state
  · intro reference history _ input
    exact BitWidth.Clog.runtimeClog_circuit_execute width refs.modulus refs.counter
      refs.activeWidth refs.flag environment reference input
  · intro reference history _ input
    simp only [Circuit.execute_seq, BitWord.bitWord_instruction_execute,
      State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
    exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma positive_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (positiveArm (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := positiveStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [positiveArm, positiveStep, Circuit.execute_seq, BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma choose_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (choose (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := chooseStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical (environment := environment) (readBack refs.flag)
    (positiveArm (model := model) refs) (.id ctx)
    (Circuit.preserveHiddenRecord (model := model) (positiveStep (model := model) refs))
    (Circuit.preserveHiddenRecord (model := model) (fun store => (store, ())))
    ?_ ?_ Reference state).trans ?_
  · intro reference history _ input
    exact (positive_execute refs reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ input
    exact (Circuit.execute_id_mapClassical (environment := environment) reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases chosen : (entry.1.read (readBack refs.flag)).toBool <;>
      simp only [Circuit.conditionalClassicalStep, Circuit.preserveHiddenRecord, chooseStep,
        chosen, Bool.false_eq_true, ↓reduceIte] <;> rfl

private lemma round_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (round (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := roundStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord _ _ environment
    (BitWord.instructionStep (execution := model) (compareOp refs)) (chooseStep refs)
    (fun _ _ _ input => BitWord.bitWord_instruction_execute (execution := model)
      (compareOp refs) environment input)
    (fun reference _ _ input => choose_execute refs reference input) Reference state

private def loopStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (Circuit.iterate width (round (model := model) refs)).Path :=
  let update := fun current => (roundStep (model := model) refs current).1
  (update^[width] store, fun (index : Fin width) => (roundStep (model := model) refs
    (update^[index.val] store)).2)

private lemma iterate_with_hidden (refs : Refs ctx width) (stores : Store ctx × model.HiddenState)
    (count : Nat) :
    ((fun entry => ((roundStep (model := model) refs entry.1).1, entry.2))^[count] stores) =
      (((fun store => (roundStep (model := model) refs store).1)^[count] stores.1), stores.2) := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]

/-- The complete mask computation retains the original Reference and full chronological path. -/
lemma execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := step refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord _ _ environment (initializeStep refs)
    (loopStep refs) (fun reference _ _ input => initialize_execute refs reference input)
      ?_ Reference state
  intro reference history _ input
  refine (Circuit.execute_iterate_mapClassical environment (round (model := model) refs)
    (Circuit.preserveHiddenRecord (model := model) (roundStep (model := model) refs))
    (fun localReference _ _ current => (round_execute refs localReference current).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)) width reference input).trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  simp only [Circuit.preserveHiddenRecord, iterate_with_hidden, loopStep]

omit [BitWord.Selected model] in
/-- Actual masked candidate is the low active word of that same decoded proposal. -/
lemma lowOp_read (mask : CInputRef ctx (.unsignedWord width))
    (candidate : CWriteRef ctx (.unsignedWord width)) (before : Store ctx) {active : Nat}
    (fits : active ≤ width) (correctMask : (before.read mask).toNat = 2 ^ active - 1) :
    ((before.applyOp (lowOp mask candidate)).read (readBack candidate)).toNat =
      (before.read (readBack candidate)).toNat % 2 ^ active := by
  change ((before.applyOp (lowOp mask candidate)).read
    (.storage (lowOp mask candidate).outputRef.toCStorageRef)).toNat = _
  rw [Store.read_applyOp_output]
  change (((before.read (readBack candidate)).toNat &&& (before.read mask).toNat)
    % 2 ^ width) = _
  rw [correctMask, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (Nat.two_pow_pos active)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fits))

private lemma initialized_values (refs : Refs ctx width) (separated : Separated refs)
    (store : Store ctx) :
    let initialized := (initializeStep (model := model) refs store).1
    (initialized.read (readBack refs.counter)).toNat = Nat.clog 2 (store.read refs.modulus).toNat ∧
      (initialized.read (readBack refs.mask)).toNat = 0 ∧
      initialized.read refs.zero = store.read refs.zero := by
  let counted := (BitWidth.Clog.circuitStep (model := model) width refs.modulus
    refs.counter refs.activeWidth refs.flag store).1
  let copied := counted.applyOp (counterOp refs)
  let cleared := copied.applyOp (clearOp refs)
  change (cleared.read (readBack refs.counter)).toNat =
      Nat.clog 2 (store.read refs.modulus).toNat ∧
    (cleared.read (readBack refs.mask)).toNat = 0 ∧
    cleared.read refs.zero = store.read refs.zero
  have copyValue : copied.read (readBack refs.counter) = counted.read (readBack refs.activeWidth) :=
    Store.read_applyOp_output counted (counterOp refs)
  have maskValue := congrArg CShape.Value.toNat (Store.read_applyOp_output copied (clearOp refs))
  change (cleared.read (readBack refs.mask)).toNat =
    (((copied.read (readBack refs.mask)).toNat ^^^
      (copied.read (readBack refs.mask)).toNat) % 2 ^ width) at maskValue
  refine ⟨?_, by simpa only [Nat.xor_self, Nat.zero_mod] using maskValue, ?_⟩
  · rw [show cleared.read (readBack refs.counter) = copied.read (readBack refs.counter) from
      Store.read_applyOp_of_not_mem_storageKeys copied (clearOp refs) (readBack refs.counter)
        (fun member => separated.counterMask (List.mem_singleton.mp member).symm), copyValue]
    exact BitWidth.Clog.runtimeClog_circuit_read width refs.modulus refs.counter
      refs.activeWidth refs.flag
      ⟨separated.counterModulus, separated.widthModulus, separated.flagModulus,
        separated.counterWidth, separated.flagWidth⟩ store
  · calc
      cleared.read refs.zero = copied.read refs.zero :=
        Store.read_applyOp_of_not_mem_storageKeys copied (clearOp refs) refs.zero
          separated.maskZero
      _ = counted.read refs.zero :=
        Store.read_applyOp_of_not_mem_storageKeys counted (counterOp refs) refs.zero
          separated.counterZero
      _ = store.read refs.zero :=
        BitWidth.Clog.runtimeClog_circuit_read_other width refs.modulus refs.counter
          refs.activeWidth refs.flag refs.zero separated.counterZero separated.widthZero
          separated.flagZero store

omit [BitWord.Selected model] in
private lemma decrement_value (refs : Refs ctx width) (store : Store ctx)
    (positive : 0 < (store.read (readBack refs.counter)).toNat) :
    (((store.applyOp (decrementOp refs)).read (readBack refs.counter)).toNat) =
      (store.read (readBack refs.counter)).toNat - 1 := by
  let count := (store.read (readBack refs.counter)).toNat
  have bound := (store.read (readBack refs.counter)).toNat_lt
  have oneBelow : 1 < 2 ^ (width + 1) := Nat.one_lt_two_pow (by omega)
  have value := congrArg CShape.Value.toNat (Store.read_applyOp_output store (decrementOp refs))
  change ((store.applyOp (decrementOp refs)).read (readBack refs.counter)).toNat =
    (count + 2 ^ (width + 1) - (1 % 2 ^ (width + 1))) % 2 ^ (width + 1) at value
  rw [value, Nat.mod_eq_of_lt oneBelow]
  have reorder : count + 2 ^ (width + 1) - 1 = count - 1 + 2 ^ (width + 1) := by
    change 0 < count at positive
    omega
  rw [reorder, Nat.add_mod_right, Nat.mod_eq_of_lt]
  exact (Nat.sub_le _ _).trans_lt bound

private lemma advance_values (refs : Refs ctx width) (separated : Separated refs)
    (store : Store ctx) (zero : (store.read refs.zero).toNat = 0) :
    let count := (store.read (readBack refs.counter)).toNat
    let mask := (store.read (readBack refs.mask)).toNat
    let after := (roundStep (model := model) refs store).1
    (after.read (readBack refs.counter)).toNat = count - 1 ∧
      (after.read (readBack refs.mask)).toNat =
        (if 0 < count then (2 * mask + 1) % 2 ^ width else mask) ∧
      after.read refs.zero = store.read refs.zero := by
  let count := (store.read (readBack refs.counter)).toNat
  let mask := (store.read (readBack refs.mask)).toNat
  let compared := store.applyOp (compareOp refs)
  let shifted := compared.applyOp (shiftOp refs)
  let appended := shifted.applyOp (appendOp refs)
  let reduced := appended.applyOp (decrementOp refs)
  have flag : (compared.read (readBack refs.flag)).toBool = decide (0 < count) := by
    have value := congrArg CShape.Value.toBool (Store.read_applyOp_output store (compareOp refs))
    change (compared.read (readBack refs.flag)).toBool =
      decide ((store.read refs.zero).toNat < count) at value
    rw [zero] at value
    exact value
  have countCompared : compared.read (readBack refs.counter) = store.read
      (readBack refs.counter) :=
    Store.read_applyOp_of_not_mem_storageKeys store (compareOp refs) (readBack refs.counter)
      (fun member => separated.flagCounter (List.mem_singleton.mp member))
  have maskCompared : compared.read (readBack refs.mask) = store.read (readBack refs.mask) :=
    Store.read_applyOp_of_not_mem_storageKeys store (compareOp refs) (readBack refs.mask)
      (fun member => separated.flagMask (List.mem_singleton.mp member))
  have zeroCompared : compared.read refs.zero = store.read refs.zero :=
    Store.read_applyOp_of_not_mem_storageKeys store (compareOp refs) refs.zero separated.flagZero
  have selectedStore : (roundStep (model := model) refs store).1 =
      if (compared.read (readBack refs.flag)).toBool then reduced else compared := by
    change (chooseStep (model := model) refs compared).1 = _
    cases chosen : (compared.read (readBack refs.flag)).toBool <;>
      simp only [chooseStep, chosen, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only
  rw [selectedStore]
  by_cases positive : 0 < count
  · simp only [flag, positive, decide_true, ↓reduceIte]
    have countAppended : appended.read (readBack refs.counter) =
        store.read (readBack refs.counter) := by
      rw [show appended.read (readBack refs.counter) = shifted.read (readBack refs.counter) from
        Store.read_applyOp_of_not_mem_storageKeys shifted (appendOp refs) (readBack refs.counter)
          (fun member => separated.counterMask (List.mem_singleton.mp member).symm)]
      rw [show shifted.read (readBack refs.counter) = compared.read (readBack refs.counter) from
        Store.read_applyOp_of_not_mem_storageKeys compared (shiftOp refs) (readBack refs.counter)
          (fun member => separated.counterMask (List.mem_singleton.mp member).symm)]
      exact countCompared
    have maskShifted := congrArg CShape.Value.toNat
      (Store.read_applyOp_output compared (shiftOp refs))
    change (shifted.read (readBack refs.mask)).toNat =
      (2 * (compared.read (readBack refs.mask)).toNat) % 2 ^ width at maskShifted
    have maskAppended := congrArg CShape.Value.toNat
      (Store.read_applyOp_output shifted (appendOp refs))
    change (appended.read (readBack refs.mask)).toNat =
      ((shifted.read (readBack refs.mask)).toNat + 1) % 2 ^ width at maskAppended
    refine ⟨?_, ?_, ?_⟩
    · rw [decrement_value refs appended (by rwa [countAppended]), countAppended]
    · rw [show reduced.read (readBack refs.mask) = appended.read (readBack refs.mask) from
        Store.read_applyOp_of_not_mem_storageKeys appended (decrementOp refs) (readBack refs.mask)
          (fun member => separated.counterMask (List.mem_singleton.mp member))]
      rw [maskAppended, maskShifted, maskCompared, Nat.mod_add_mod]
      change (2 * mask + 1) % 2 ^ width =
        if 0 < count then (2 * mask + 1) % 2 ^ width else mask
      rw [ite_eq_left positive]
    · exact (Store.read_applyOp_of_not_mem_storageKeys appended (decrementOp refs) refs.zero
        separated.counterZero).trans
        ((Store.read_applyOp_of_not_mem_storageKeys shifted (appendOp refs) refs.zero
          separated.maskZero).trans
          ((Store.read_applyOp_of_not_mem_storageKeys compared (shiftOp refs) refs.zero
            separated.maskZero).trans zeroCompared))
  · simp only [flag, positive, decide_false, Bool.false_eq_true, ↓reduceIte]
    have countZero : count = 0 := by omega
    refine ⟨?_, ?_, zeroCompared⟩
    · rw [countCompared]
      change count = count - 1
      omega
    · rw [maskCompared]
      change mask = (if 0 < count then (2 * mask + 1) % 2 ^ width else mask)
      rw [ite_eq_right positive]

private lemma mask_rounds (refs : Refs ctx width) (separated : Separated refs)
    (start : Store ctx) (active rounds : Nat) (fits : active ≤ width)
    (initialCount : (start.read (readBack refs.counter)).toNat = active)
    (initialMask : (start.read (readBack refs.mask)).toNat = 0)
    (initialZero : (start.read refs.zero).toNat = 0) :
    let current := (fun store => (roundStep (model := model) refs store).1)^[rounds] start
    (current.read (readBack refs.counter)).toNat = active - rounds ∧
      (current.read (readBack refs.mask)).toNat = 2 ^ min rounds active - 1 ∧
      (current.read refs.zero).toNat = 0 := by
  induction rounds with
  | zero => simpa only [Function.iterate_zero_apply, Nat.sub_zero, Nat.zero_min, pow_zero,
      Nat.sub_self] using And.intro initialCount (And.intro initialMask initialZero)
  | succ rounds ih =>
      let cur := (fun store => (roundStep (model := model) refs store).1)^[rounds] start
      change (cur.read (readBack refs.counter)).toNat = active - rounds ∧
        (cur.read (readBack refs.mask)).toNat = 2 ^ min rounds active - 1 ∧
        (cur.read refs.zero).toNat = 0 at ih
      rw [Function.iterate_succ_apply']
      have values := advance_values refs separated cur ih.2.2
      dsimp only at values
      refine ⟨?_, ?_, (congrArg CShape.Value.toNat values.2.2).trans ih.2.2⟩
      · rw [values.1, ih.1]
        omega
      · rw [values.2.1, ih.1, ih.2.1]
        by_cases more : rounds < active
        · have bounded : 2 ^ (rounds + 1) ≤ 2 ^ width :=
            Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (by omega)
          have positive := Nat.two_pow_pos rounds
          rw [ite_eq_left (by omega : 0 < active - rounds), min_eq_left more.le,
            min_eq_left (show rounds + 1 ≤ active by omega)]
          have appendValue : 2 * (2 ^ rounds - 1) + 1 = 2 ^ (rounds + 1) - 1 := by
            rw [Nat.pow_succ]
            omega
          rw [appendValue, Nat.mod_eq_of_lt (by omega)]
        · rw [ite_eq_right (by omega : ¬ 0 < active - rounds),
            min_eq_right (by omega : active ≤ rounds),
            min_eq_right (by omega : active ≤ rounds + 1)]

/-- The paid program materializes the exact low-width mask, including zero and full capacity. -/
lemma step_mask (refs : Refs ctx width) (separated : Separated refs) (original : Store ctx)
    (zero : (original.read refs.zero).toNat = 0)
    (fits : (original.read refs.modulus).toNat ≤ 2 ^ width) :
    ((step (model := model) refs original).1.read (readBack refs.mask)).toNat =
      2 ^ Nat.clog 2 (original.read refs.modulus).toNat - 1 := by
  have initialized := initialized_values (model := model) refs separated original
  have exponentFits := (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : Nat))).2 fits
  have allRounds := mask_rounds refs separated (initializeStep (model := model) refs original).1
    (Nat.clog 2 (original.read refs.modulus).toNat) width exponentFits
    initialized.1 initialized.2.1 ((congrArg CShape.Value.toNat initialized.2.2).trans zero)
  exact allRounds.2.1.trans (by rw [min_eq_right exponentFits])

/-- The complete mask computation preserves every original read outside its four writes. -/
lemma step_preserves (refs : Refs ctx width) (store : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (counterFree : refs.counter.key ∉ other.storageKeys)
    (widthFree : refs.activeWidth.key ∉ other.storageKeys)
    (flagFree : refs.flag.key ∉ other.storageKeys) (maskFree : refs.mask.key ∉ other.storageKeys) :
    (step (model := model) refs store).1.read other = store.read other := by
  let counted := (BitWidth.Clog.circuitStep (model := model) width refs.modulus
    refs.counter refs.activeWidth refs.flag store).1
  let copied := counted.applyOp (counterOp refs)
  let initial := copied.applyOp (clearOp refs)
  have maskedBefore : initial.read other = store.read other :=
    (Store.read_applyOp_of_not_mem_storageKeys copied (clearOp refs) other maskFree).trans
      ((Store.read_applyOp_of_not_mem_storageKeys counted (counterOp refs) other counterFree).trans
        (BitWidth.Clog.runtimeClog_circuit_read_other width refs.modulus refs.counter
          refs.activeWidth refs.flag other counterFree widthFree flagFree store))
  have oneRound (before : Store ctx) :
      (roundStep (model := model) refs before).1.read other = before.read other := by
    let compared := before.applyOp (compareOp refs)
    have same : compared.read other = before.read other :=
      Store.read_applyOp_of_not_mem_storageKeys before (compareOp refs) other flagFree
    change (chooseStep (model := model) refs compared).1.read other = _
    cases chosen : (compared.read (readBack refs.flag)).toBool
    · simpa only [chooseStep, chosen, Bool.false_eq_true, ↓reduceIte] using same
    · simp only [chooseStep, chosen, ↓reduceIte]
      let shifted := compared.applyOp (shiftOp refs)
      let appended := shifted.applyOp (appendOp refs)
      change (appended.applyOp (decrementOp refs)).read other = _
      exact (Store.read_applyOp_of_not_mem_storageKeys appended (decrementOp refs)
        other counterFree).trans
          ((Store.read_applyOp_of_not_mem_storageKeys shifted (appendOp refs)
            other maskFree).trans
              ((Store.read_applyOp_of_not_mem_storageKeys compared (shiftOp refs)
                other maskFree).trans same))
  have allRounds (count : Nat) :
      ((fun before => (roundStep (model := model) refs before).1)^[count] initial).read
        other = store.read other := by
    induction count with
    | zero => exact maskedBefore
    | succ count ih =>
      rw [Function.iterate_succ_apply']
      exact (oneRound _).trans ih
  exact allRounds width

end

end QuantumAlg.Factoring.ShorStyle.Canonical.Sampler.Capacity.Mask
