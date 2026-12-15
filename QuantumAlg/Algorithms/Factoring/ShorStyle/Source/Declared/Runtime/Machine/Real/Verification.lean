/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.FactorRange.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Nat.ModCheck.Correctness
import all QuantumAlg.Components.Classical.NumberTheory.Nat.ModCheck.Resources
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Util.NumberTheory.Factoring

/-!
# Paid verification of a stored factor candidate

The range test pays for both comparisons and their conjunction. Only the
successful fixed arm runs the actual remainder check. The range bit is also
the final verification bit. The false arm preserves the complete checked store.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.PaidVerification

open Execution ClassicalRoutines.NumberTheory

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- References to the actual recovery output, input modulus, and caller-owned scratch. -/
structure Refs (ctx : RuntimeCtx kind) (width : Nat) where
  range : FactorRange.Refs ctx width
  division : CWriteRef ctx (.product (.unsignedWord width) (.unsignedWord width))
  divisionRole : division.toCStorageRef.role = .workspace
  zero : CInputRef ctx (.unsignedWord width)
  lowerRole : range.lower.toCStorageRef.role = .workspace

/-- Division reads the same candidate and modulus as the already paid range test. -/
def remainderRefs (refs : Refs ctx width) : NatModCheck.Refs ctx width width where
  numerator := refs.range.modulus
  divisor := refs.range.candidate
  division := refs.division
  divisionRole := refs.divisionRole
  zero := refs.zero
  accepted := refs.range.lower
  acceptedRole := refs.lowerRole

/-- The range writes preserve the stored division operands and the actual zero input. -/
structure Separation (refs : Refs ctx width) : Prop where
  lowerFree : refs.range.lower.key ∉
    (CInputRef.product refs.range.candidate refs.range.modulus).storageKeys
  upperFree : refs.range.upper.key ∉
    (CInputRef.product refs.range.candidate refs.range.modulus).storageKeys
  lowerZero : refs.range.lower.key ∉ refs.zero.storageKeys
  upperZero : refs.range.upper.key ∉ refs.zero.storageKeys
  distinct : refs.range.upper.key ≠ refs.range.lower.key
  remainder : NatModCheck.Separation (remainderRefs refs)

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Read the combined actual range result and run one fixed paid remainder circuit if true. -/
def finish (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (NatModCheck.writeInput refs.range.lower)
    (NatModCheck.into (remainderRefs refs)) (.id ctx)

/-- The physical verification circuit reads stored operands and writes the paid decision. -/
def code (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (FactorRange.code refs.range) (finish refs)

/-- Keep the true division/equality path or the false identity path. -/
def finishStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (finish (model := model) refs).Path :=
  if (store.read (NatModCheck.writeInput refs.range.lower)).toBool then
    let result := NatModCheck.step (model := model) (remainderRefs refs) store
    (result.1, Sum.inl result.2)
  else
    (store, Sum.inr ())

/-- Keep the entire actual chronological verification path. -/
def step (refs : Refs ctx width) (store : Store ctx) : Store ctx × (code
    (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (FactorRange.code refs.range) (finish refs)
    (FactorRange.executionStep refs.range) (finishStep refs) store

variable {environment : model.Environment}

/-- Both fixed arms keep every incoming hidden, history and external reference block. -/
lemma finish_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (finish (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := finishStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical (environment := environment)
    (NatModCheck.writeInput refs.range.lower) (NatModCheck.into (remainderRefs refs))
    (.id ctx) (Circuit.preserveHiddenRecord (model := model)
      (NatModCheck.step (model := model) (remainderRefs refs)))
    (Circuit.preserveHiddenRecord (model := model) (fun before => (before, ())))
    ?_ ?_ Reference state).trans ?_
  · intro reference history _ input
    exact (NatModCheck.into_execute (remainderRefs refs) reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · intro reference history _ input
    exact (Circuit.execute_id_mapClassical (environment := environment) reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · apply ExecutionState.executionState_mapClassical_congr
    funext entry
    cases chosen : (entry.1.read (NatModCheck.writeInput refs.range.lower)).toBool <;>
      simp only [Circuit.conditionalClassicalStep, Circuit.preserveHiddenRecord, finishStep,
        chosen, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- The verification has a complete store/path law with arbitrary external reference. -/
lemma code_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (code (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := step refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord _ _ environment _ _
    (fun reference _ _ input => FactorRange.code_execute refs.range reference input)
    (fun reference _ _ input => finish_execute refs reference input) Reference state

private lemma step_store (refs : Refs ctx width) (store : Store ctx) :
    (step (model := model) refs store).1 =
      let checked := FactorRange.storeStep refs.range store
      if (checked.read (NatModCheck.writeInput refs.range.lower)).toBool then
        (NatModCheck.step (model := model) (remainderRefs refs) checked).1
      else checked := by
  let checked := FactorRange.storeStep refs.range store
  change (finishStep refs checked).1 = if (checked.read
    (NatModCheck.writeInput refs.range.lower)).toBool then
      (NatModCheck.step (model := model) (remainderRefs refs) checked).1 else checked
  cases chosen : (checked.read (NatModCheck.writeInput refs.range.lower)).toBool <;>
    simp only [finishStep, chosen, Bool.false_eq_true, ↓reduceIte]

/-- The actual output bit tests both nontriviality and divisibility of the original stored words. -/
lemma accepted (refs : Refs ctx width) (separated : Separation refs) (store : Store ctx)
    (one : (store.read refs.range.one).toNat = 1) (zero : (store.read refs.zero).toNat = 0) :
    ((step (model := model) refs store).1.read
      (NatModCheck.writeInput refs.range.lower)).toBool =
      decide (1 < (store.read refs.range.candidate).toNat ∧
        (store.read refs.range.candidate).toNat < (store.read refs.range.modulus).toNat ∧
        (store.read refs.range.modulus).toNat % (store.read refs.range.candidate).toNat = 0) := by
  let checked := FactorRange.storeStep refs.range store
  let d := (store.read refs.range.candidate).toNat
  let N := (store.read refs.range.modulus).toNat
  have rangeResult : (checked.read (NatModCheck.writeInput refs.range.lower)).toBool =
      (decide (1 < d) && decide (d < N)) := by
    rw [FactorRange.result refs.range store separated.lowerFree separated.distinct, one]
  rw [step_store]
  change ((if (checked.read (NatModCheck.writeInput refs.range.lower)).toBool then
    (NatModCheck.step (model := model) (remainderRefs refs) checked).1 else checked).read
    (NatModCheck.writeInput refs.range.lower)).toBool = decide (1 < d ∧ d < N ∧ N % d = 0)
  by_cases lower : 1 < d
  · by_cases upper : d < N
    · have candidate := FactorRange.read_other refs.range refs.range.candidate
        (fun h => separated.lowerFree (List.mem_append_left _ h))
        (fun h => separated.upperFree (List.mem_append_left _ h)) store
      have modulus := FactorRange.read_other refs.range refs.range.modulus
        (fun h => separated.lowerFree (List.mem_append_right _ h))
        (fun h => separated.upperFree (List.mem_append_right _ h)) store
      have zeroAfter := FactorRange.read_other refs.range refs.zero
        separated.lowerZero separated.upperZero store
      have admissible : NatModCheck.InitialConditions checked (remainderRefs refs) := by
        change 0 < (checked.read refs.range.candidate).toNat ∧
          (checked.read refs.zero).toNat = 0
        rw [candidate, zeroAfter, zero]
        exact ⟨Nat.lt_trans Nat.zero_lt_one lower, rfl⟩
      have result := NatModCheck.into_accepted (model := model) (remainderRefs refs)
        separated.remainder checked admissible
      change ((NatModCheck.step (model := model) (remainderRefs refs) checked).1.read
        (NatModCheck.writeInput refs.range.lower)).toBool = decide (
          (checked.read refs.range.modulus).toNat % (checked.read refs.range.candidate).toNat = 0)
        at result
      rw [modulus, candidate] at result
      simpa [rangeResult, lower, upper, d, N] using result
    · simp [rangeResult, lower, upper, d, N]
  · simp [rangeResult, lower, d, N]

/-- An accepted actual verification for a declared semiprime certifies the same stored candidate. -/
lemma accepted_factor (refs : Refs ctx width) (separated : Separation refs) (store : Store ctx)
    (one : (store.read refs.range.one).toNat = 1) (zero : (store.read refs.zero).toNat = 0)
    {N : Nat} (declared : QuantumAlg.NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulusValue : (store.read refs.range.modulus).toNat = N)
    (verified : ((step (model := model) refs store).1.read
      (NatModCheck.writeInput refs.range.lower)).toBool = true) :
    (store.read refs.range.candidate).toNat = declared.leftFactor ∨
      (store.read refs.range.candidate).toNat = declared.rightFactor := by
  have arithmetic := of_decide_eq_true ((accepted (model := model) refs separated store
    one zero).symm.trans verified)
  have upper := arithmetic.2.1
  have remainder := arithmetic.2.2
  rw [modulusValue] at upper remainder
  exact declared.nontrivial_factor_eq_declared (Nat.dvd_of_mod_eq_zero remainder)
    arithmetic.1 upper

/-- The verifier preserves every structural caller read outside the three actual writes. -/
lemma preserves (refs : Refs ctx width) (store : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (lowerFree : refs.range.lower.key ∉ other.storageKeys)
    (upperFree : refs.range.upper.key ∉ other.storageKeys)
    (divisionFree : refs.division.key ∉ other.storageKeys) :
    (step (model := model) refs store).1.read other = store.read other := by
  rw [step_store]
  let checked := FactorRange.storeStep refs.range store
  change (if (checked.read (NatModCheck.writeInput refs.range.lower)).toBool then
    (NatModCheck.step (model := model) (remainderRefs refs) checked).1 else checked).read other =
    store.read other
  have rangeFrame := FactorRange.read_other refs.range other lowerFree upperFree store
  split
  · exact (NatModCheck.into_callerFrame (model := model) (remainderRefs refs) checked
      other divisionFree lowerFree).trans rangeFrame
  · exact rangeFrame

/-- The alternate fixed arm and all sequence and conditional nodes are included. -/
lemma code_size (refs : Refs ctx width) : (code (model := model) refs).size = 11 := rfl

/-- Public-width ledger for three range events and the two possible divisibility events. -/
def eventBudget (width : Nat) : ResourcePool model :=
  FactorRange.eventBudget width + NatModCheck.eventEnvelope width width

/-- Every retained path is bounded by that separate public-width native ledger. -/
lemma code_pool_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).resourcePool path ≤ eventBudget (model := model) width := by
  change (FactorRange.code (model := model) refs.range).Path ×
    ((NatModCheck.into (model := model) (remainderRefs refs)).Path ⊕ Unit) at path
  rcases path with ⟨rangePath, tailPath | tailPath⟩
  · change (FactorRange.code (model := model) refs.range).resourcePool rangePath +
      (NatModCheck.into (model := model) (remainderRefs refs)).resourcePool tailPath ≤ _
    rw [FactorRange.code_pool, NatModCheck.into_resourcePool, eventBudget]
  · change (FactorRange.code (model := model) refs.range).resourcePool rangePath +
      (0 : ResourcePool model) ≤ _
    rw [FactorRange.code_pool, eventBudget]
    exact add_le_add_right
      (show (0 : ResourcePool model) ≤ NatModCheck.eventEnvelope (model := model) width width
        from zero_le) _

/-- The successful division arm contributes two steps and the rejected arm contributes zero. -/
lemma code_depth_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).depth (fun _ => 1) path ≤ 5 := by
  change (FactorRange.code (model := model) refs.range).Path ×
    ((NatModCheck.into (model := model) (remainderRefs refs)).Path ⊕ Unit) at path
  rcases path with ⟨rangePath, tailPath | tailPath⟩
  · change (FactorRange.code (model := model) refs.range).depth (fun _ => 1) rangePath +
      (NatModCheck.into (model := model) (remainderRefs refs)).depth (fun _ => 1) tailPath ≤ _
    rw [FactorRange.code_unitDepth, NatModCheck.into_depth]
  · change (FactorRange.code (model := model) refs.range).depth (fun _ => 1) rangePath + 0 ≤ _
    rw [FactorRange.code_unitDepth]
    decide

private lemma code_visited (refs : Refs ctx width) (path : (code (model := model) refs).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈ (code (model := model) refs).visitedContexts path) : visited = ctx := by
  change (FactorRange.code (model := model) refs.range).Path ×
    ((NatModCheck.into (model := model) (remainderRefs refs)).Path ⊕ Unit) at path
  rcases path with ⟨rangePath, tailPath | tailPath⟩
  · change visited ∈ (FactorRange.code (model := model) refs.range).visitedContexts rangePath ++
      (NatModCheck.into (model := model) (remainderRefs refs)).visitedContexts tailPath at present
    rcases List.mem_append.mp present with left | right
    · exact FactorRange.code_visited refs.range rangePath visited left
    · rw [NatModCheck.into_visited] at right
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using right
  · change visited ∈ (FactorRange.code (model := model) refs.range).visitedContexts rangePath ++
      [ctx] at present
    rcases List.mem_append.mp present with left | right
    · exact FactorRange.code_visited refs.range rangePath visited left
    · exact List.mem_singleton.mp right

/-- The caller already supplies every resident cell visited by the verifier. -/
lemma code_resident_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).peakResidentSpace path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  exact (code_visited refs path visited present) ▸ le_rfl

/-- The caller's own workspace roles account for every auxiliary cell used by the verifier. -/
lemma code_auxiliary_le (refs : Refs ctx width) (path : (code (model := model) refs).Path) :
    (code (model := model) refs).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  exact (code_visited refs path visited present) ▸ le_rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.PaidVerification
