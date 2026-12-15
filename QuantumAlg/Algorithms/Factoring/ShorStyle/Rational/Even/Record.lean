/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Attempt
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Round.Sound

/-! # The fixed paid even arm returns the same checked factor without executing the sampler -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines ClassicalWorkspace

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev fixedEvenCode {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (refs : CapacityRecovery.Refs ctx width) :
    Circuit model ctx ctx :=
  .seq (CapacityRecovery.clear refs.zero)
    (.seq (ConstantWord.circuit refs.one 1) (CapacityRecovery.even refs))

private abbrev fixedEvenStep {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (refs : CapacityRecovery.Refs ctx width) :=
  Circuit.sequenceStoreRecord (CapacityRecovery.clear (model := model) refs.zero)
    (.seq (ConstantWord.circuit refs.one 1) (CapacityRecovery.even refs))
    (BitWord.instructionStep (execution := model) (CapacityRecovery.clearWord refs.zero))
    (Circuit.sequenceStoreRecord (ConstantWord.circuit (model := model) refs.one 1)
      (CapacityRecovery.even refs) (CapacityRecovery.literalStep refs.one 1)
      (CapacityRecovery.evenStep refs))

private lemma fixedEven_execute {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (refs : CapacityRecovery.Refs ctx width)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (fixedEvenCode (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := fixedEvenStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine Circuit.execute_sequenceStoreRecord _ _ environment _ _
    (fun _ _ _ input => BitWord.bitWord_instruction_execute (CapacityRecovery.clearWord refs.zero)
      environment input) ?_ Reference state
  intro reference history _ input
  refine Circuit.execute_sequenceStoreRecord _ _ environment _ _
    (CapacityRecovery.literal_execute refs.one 1 environment) ?_ reference input
  intro localReference localHistory _ current
  exact Circuit.execute_sequenceStoreRecord (ConstantWord.circuit (model := model)
    refs.candidate 2) (CapacityRecovery.verifyAndPack refs) environment
    (CapacityRecovery.literalStep refs.candidate 2) (CapacityRecovery.verifyStep refs)
    (CapacityRecovery.literal_execute refs.candidate 2 environment)
    (CapacityRecovery.verify_execute refs environment) localReference current

private lemma fixedEven_same_store {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {N width : Nat} (refs : CapacityRecovery.Refs ctx width)
    (store : Store ctx) (evenValue : Even N) (represented : (store.read refs.modulus).toNat = N)
    (zeroModulus : refs.zero.key ∉ refs.modulus.storageKeys)
    (oneModulus : refs.one.key ∉ refs.modulus.storageKeys) :
    (fixedEvenStep (model := model) refs store).1 = (CapacityRecovery.step (model := model)
      refs store).1 := by
  let initial := CapacityRecovery.initializedStore (model := model) refs store
  have belongs : (initial.read refs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (CapacityRecovery.initialized_read_other (model := model) refs
      store refs.modulus zeroModulus oneModulus)).trans represented
  have low : (initial.read (.wordBitGet refs.modulus (Fin.last width))).toBool = false :=
    CapacityRecovery.even_read (initial.read refs.modulus) (by rwa [belongs])
  change (CapacityRecovery.evenStep (model := model) refs initial).1 =
    (Circuit.ifBitStoreRecord (.wordBitGet refs.modulus (Fin.last width))
      (CapacityRecovery.oddBranch (model := model) refs) (CapacityRecovery.even refs)
      (CapacityRecovery.oddStep refs) (CapacityRecovery.evenStep refs) initial).1
  symm
  refine (Circuit.ifBitStoreRecord_store (.wordBitGet refs.modulus (Fin.last width))
    (CapacityRecovery.oddBranch (model := model) refs) (CapacityRecovery.even refs)
    (CapacityRecovery.oddStep refs) (CapacityRecovery.evenStep refs) initial).trans ?_
  rw [low, ite_eq_right Bool.false_ne_true]

/-- The actual even recovery writes factor two and preserves each unrelated read on legal stores. -/
lemma evenRecover_record {ctx : RuntimeCtx .quantum} {N width : Nat}
    (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (bounds : DeclaredSource.RegisterBounds N width)
    (evenValue : Even N) (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (parameter : CInputRef ctx (ParameterShape width)) (phase : CInputRef ctx (.bits (2 * width)))
    (output : CWriteRef ctx (.option (.unsignedWord width))) :
    ∃ record : Store ctx → Store ctx × (evenRecover modulus parameter phase output).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History)),
        (evenRecover modulus parameter phase output).execute (CapacityQuery.environment bounds)
          Reference state = state.mapClassical (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))) ∧
      ∀ before, (before.read modulus).toNat = N →
        (record before).1.read (FirstAccepted.cellRead output) =
            .optionSome (CShape.wordOfNat width 2) ∧
          (∀ {shape : CShape} (other : CInputRef ctx shape),
            output.key ∉ other.storageKeys → (record before).1.read other = before.read other) := by
  let environment := CapacityQuery.environment bounds
  let post := fun (before after : Store ctx) => (before.read modulus).toNat = N →
    after.read (FirstAccepted.cellRead output) = .optionSome (CShape.wordOfNat width 2) ∧
      (∀ {shape : CShape} (other : CInputRef ctx shape),
        output.key ∉ other.storageKeys → after.read other = before.read other)
  apply withCells_actualStoreRecord_post (model := CapacityQuery.model width) environment ctx
    (CapacityRound.fields width) (evenRecoveryBody modulus parameter phase output) post
  intro inner cells distinct transport separated
  let localRefs := CapacityRound.refs cells transport modulus parameter phase output
  let localStep := fixedEvenStep (model := CapacityQuery.model width) localRefs
  refine ⟨localStep, fixedEven_execute localRefs environment, ?_⟩
  intro source before reads
  let result := (localStep before).1
  have released : transport.ReadsAs (transport.restrict result) result :=
    transport.workspaceTransport_restrict_readsAs result
  refine ⟨transport.restrict result, ?_, released⟩
  intro legal
  have represented : (before.read localRefs.modulus).toNat = N :=
    (congrArg CShape.Value.toNat (reads modulus)).trans legal
  have zeroModulus := CapacityRound.separate_caller cells transport separated 8 modulus
  have oneModulus := CapacityRound.separate_caller cells transport separated 9 modulus
  have sameStore : result = (CapacityRecovery.step (model := CapacityQuery.model width)
      localRefs before).1 :=
    fixedEven_same_store localRefs before evenValue represented zeroModulus oneModulus
  have outputRead := released (.storage output.toCStorageRef)
  rw [transport.liftWrite_input] at outputRead
  have verifier := CapacityRound.actual_verifier_separated cells transport modulus parameter phase
    output distinct separated
  have factor := CapacityRecovery.code_even_result (model := CapacityQuery.model width)
    localRefs declared evenValue bounds.register_fits before represented zeroModulus oneModulus
    (CapacityRound.separate_local cells distinct 9 8 (by decide))
    (CapacityRound.separate_caller cells transport separated 7 modulus)
    (CapacityRound.separate_local cells distinct 7 9 (by decide))
    (CapacityRound.separate_local cells distinct 7 8 (by decide)) verifier
    (CapacityRound.separate_local cells distinct 12 7 (by decide))
    (CapacityRound.separate_local cells distinct 13 10 (by decide))
  refine ⟨outputRead.symm.trans ?_, ?_⟩
  · rw [sameStore]
    exact factor
  · intro shape other free
    refine (released other).symm.trans ?_
    rw [sameStore]
    exact (CapacityRound.placed_read_other cells transport separated modulus parameter phase output
      other free before).trans (reads other)

end

end QuantumAlg.Factoring.ShorStyle.Rational
