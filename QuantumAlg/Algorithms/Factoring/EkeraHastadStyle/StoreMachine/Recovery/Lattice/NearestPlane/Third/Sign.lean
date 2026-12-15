/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.NearestPlane.Third.Layout
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification.Normalization

/-!
# Actual stored-sign correction of the third numerator

The real denominator sign selects either two native in-place negation writes
or the identity. The selected path records the arm chosen by the stored flag.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeNearestPlaneThird

open ClassicalRoutines.NumberTheory.SignedWord
open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- The fixed negative arm performs the two original in-place native negation writes. -/
def numeratorNegateInto {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) : Circuit model ctx ctx :=
  magnitudeArm (writeInput refs.numerator) refs.numerator (.bit true)

/-- Store and chronological instruction paths of the fixed negative arm. -/
def numeratorNegateStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (numeratorNegateInto refs).Path :=
  magnitudeArmStep (writeInput refs.numerator) refs.numerator (.bit true) store

/-- The actual stored denominator sign selects the fixed correction or identity. -/
def numeratorSignInto {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.division.negative) (numeratorNegateInto refs) (.id ctx)

/-- The actual selected numerator store and complete fixed-arm path. -/
def numeratorSignStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (numeratorSignInto refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.division.negative) (numeratorNegateInto refs)
    (.id ctx) (numeratorNegateStep refs) (fun current => (current, ())) store

/-- The actual path includes the original negative arm exactly when its tag is left. -/
def numeratorSignNegative {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width)
    (path : (numeratorSignInto refs).Path) : Bool :=
  match path with
  | .inl _ => true
  | .inr _ => false

private lemma numeratorSignStep_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) :
    (numeratorSignStep refs store).1 =
      if (store.read (writeInput refs.division.negative)).toBool
      then (numeratorNegateStep refs store).1 else store := by
  rw [numeratorSignStep, Circuit.ifBitStoreRecord_store]

private lemma numeratorNegateInto_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (numeratorNegateInto refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := numeratorNegateStep refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [numeratorNegateInto, numeratorNegateStep, magnitudeArm, magnitudeArmStep,
    Circuit.execute_seq, BitWord.bitWord_instruction_execute, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Both fixed arms preserve histories and the full quantum-reference blocks. -/
lemma numeratorSignInto_execute {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (numeratorSignInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := numeratorSignStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_ifBitStoreRecord (writeInput refs.division.negative)
    (numeratorNegateInto refs) (.id ctx) environment (numeratorNegateStep refs)
    (fun current => (current, ()))
    (fun reference {_} _ current => numeratorNegateInto_execute refs reference current)
    ?_ Reference state
  intro reference history _ current
  refine (Circuit.execute_id_mapClassical (model := model) (allowAllocation := true)
    (environment := environment) reference current).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Actual numerator correction changes only the existing numerator cell. -/
lemma numeratorSignInto_callerFrame {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx)
    {shape : CShape} (other : CInputRef ctx shape)
    (avoids : refs.numerator.key ∉ other.storageKeys) :
    (numeratorSignStep refs store).1.read other = store.read other := by
  rw [numeratorSignStep_store]
  split
  · change (((store.applyOp (magnitudeComplementOp
      (writeInput refs.numerator) refs.numerator)).applyOp
        (magnitudeIncrementOp refs.numerator)).read other) = store.read other
    rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ avoids,
      Store.read_applyOp_of_not_mem_storageKeys _ _ _ avoids]
  · rfl

private lemma unary_read (opcode : Resource.WordUnaryOpcode) (store : Store ctx)
    (input : CInputRef ctx (.unsignedWord width)) (output : CWriteRef ctx (.unsignedWord width)) :
    (store.applyOp (.wordUnary opcode width ctx input output)).read (writeInput output) =
      opcode.eval width (store.read input) :=
  Store.read_applyOp_output store (.wordUnary opcode width ctx input output)

/-- The actual flag chooses the corresponding original integer numerator sign. -/
lemma numeratorSignInto_correct {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (store : Store ctx) (value : Int)
    (rep : RawSignedRepresents (store.read (writeInput refs.numerator)) value) :
    RawSignedRepresents ((numeratorSignStep refs store).1.read (writeInput refs.numerator))
      (if (store.read (writeInput refs.division.negative)).toBool then -value else value) := by
  rw [numeratorSignStep_store]
  split
  · change RawSignedRepresents
      (((store.applyOp (magnitudeComplementOp
        (writeInput refs.numerator) refs.numerator)).applyOp
          (magnitudeIncrementOp refs.numerator)).read (writeInput refs.numerator)) (-value)
    unfold magnitudeIncrementOp magnitudeComplementOp
    rw [unary_read .increment, unary_read .complement]
    exact rawSignedWordRepresents_negate _ value rep
  · exact rep

/-- The recorded actual flag determines the independent two-instruction or empty native trace. -/
lemma numeratorSignInto_events {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (refs : Refs ctx width) (path : (numeratorSignInto refs).Path) :
    (numeratorSignInto refs).eventTrace path =
      if numeratorSignNegative refs path then
        [.classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.wordUnary .complement width)),
          .classicalOperation (BitWord.selectedCoordinate (execution := model)
            (.wordUnary .increment width))] else [] := by
  cases path with
  | inr _ => rfl
  | inl path =>
    change _ ++ _ = _
    rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
    rfl

/-- At most two actual native operations correct the numerator sign. -/
lemma numeratorSignInto_eventCount_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width)
    (path : (numeratorSignInto refs).Path) :
    ((numeratorSignInto refs).eventTrace path).length ≤ 2 := by
  rw [numeratorSignInto_events]
  split <;> simp only [List.length_cons, List.length_nil] <;> decide

/-- The actual selected correction has unit-duration depth at most two. -/
lemma numeratorSignInto_depth_le {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (refs : Refs ctx width) (path : (numeratorSignInto refs).Path) :
    (numeratorSignInto refs).depth (fun _ => 1) path ≤ 2 := by
  cases path with
  | inl _ =>
    change 2 ≤ 2
    exact le_rfl
  | inr _ =>
    change 0 ≤ 2
    exact Nat.zero_le 2

/-- Both the identity and the two native writes jointly restore all borrowed correlations. -/
lemma numeratorSignInto_borrowedRestored {model : ExecutionModel}
    {environment : model.Environment} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (numeratorSignInto refs).BorrowedRestored Reference state
      ((numeratorSignInto refs).execute environment Reference state) := by
  exact Circuit.borrowedRestored_conditional
    (fun store => (store.read (writeInput refs.division.negative)).toBool)
    (numeratorNegateInto refs) (.id ctx) environment Reference
    (fun {_} _ current => Circuit.borrowedRestored_seq (environment := environment) _ _ current
      (Circuit.borrowedRestored_classical (environment := environment) _ _)
      (Circuit.borrowedRestored_classical (environment := environment) _ _))
    (fun {_} _ current => Circuit.borrowedRestored_id (environment := environment) current) state

/-- Every actual correction instruction, including the idle arm, retains the caller context. -/
lemma numeratorSignInto_visited {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind}
    (refs : Refs ctx width) (path : (numeratorSignInto refs).Path) :
    (numeratorSignInto refs).visitedContexts path =
      if numeratorSignNegative refs path then [ctx, ctx] else [ctx] := by
  cases path <;> rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeNearestPlaneThird
