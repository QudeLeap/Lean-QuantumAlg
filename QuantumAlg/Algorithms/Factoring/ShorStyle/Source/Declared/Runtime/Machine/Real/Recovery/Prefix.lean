/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Phase
import all QuantumAlg.Algorithms.OrderFinding.General.Recovery.Mathematics
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Runtime.Correctness
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Frame
import all QuantumAlg.Core.Execution.Classical.Composition

/-!
# The actual capacity recovery prefix and its decoded order

The native decoder consumes the same retained measurement and real modulus
that selected the query. The actual optional result and its unpacked guard
operands agree with the already established general-width recovery source.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private def decoder (refs : Refs ctx width) : Circuit model ctx ctx :=
  OrderRecovery.Native.Runtime.into refs.modulus (read refs.base) refs.phase refs.order

private def decoderStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (decoder (model := model) refs).Path :=
  OrderRecovery.Native.Runtime.intoStep refs.modulus (read refs.base) refs.phase refs.order store

/-- Full chronological record of the real stored-input recovery and unpack instructions. -/
def orderPrefixStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (orderPrefix (model := model) refs).Path :=
  let loaded := BitWord.instructionStep (execution := model) (packBase refs) store
  let recovered := decoderStep (model := model) refs loaded.1
  let unpacked := BitWord.instructionStep (execution := model) (unpackOrder refs) recovered.1
  (unpacked.1, (loaded.2, (recovered.2, unpacked.2)))

/-- The sole interpreter preserves the complete Reference block and all genuine prefix labels. -/
lemma orderPrefix_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (orderPrefix (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := orderPrefixStep (model := model) refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let base := BitWord.instruction (execution := model) (packBase refs)
  let unpack := BitWord.instruction (execution := model) (unpackOrder refs)
  let decode := decoder (model := model) refs
  let endStep := Circuit.sequenceStoreRecord decode unpack (decoderStep refs)
    (BitWord.instructionStep (execution := model) (unpackOrder refs))
  refine Circuit.execute_sequenceStoreRecord base (.seq decode unpack) environment
    (BitWord.instructionStep (execution := model) (packBase refs)) endStep
    (fun _ _ _ input => BitWord.bitWord_instruction_execute (packBase refs) environment input)
      ?_ Reference state
  intro reference history _ input
  exact Circuit.execute_sequenceStoreRecord decode unpack environment (decoderStep refs)
    (BitWord.instructionStep (execution := model) (unpackOrder refs))
    (fun localReference _ _ before => OrderRecovery.Native.Runtime.nativeRecovery_into_execute
      refs.modulus (read refs.base) refs.phase refs.order localReference before)
    (fun _ _ _ before => BitWord.bitWord_instruction_execute (unpackOrder refs) environment before)
    reference input

omit [BitWord.Selected model] in
private lemma base_after_load (refs : Refs ctx width) (store : Store ctx)
    (value : Fin (2 ^ width)) (base : (store.read refs.parameter).first.toNat = value.val) :
    (store.applyOp (packBase refs)).read (read refs.base) = .canonicalResidue value := by
  let loaded := store.applyOp (packBase refs)
  have packed : (loaded.read (read refs.base)).residueEncoding.val = value.val :=
    (congrArg (fun value => value.residueEncoding.val)
      (Store.read_applyOp_output store (packBase refs))).trans
      ((ClassicalOp.eval_packCanonicalResidue_encoding width ctx (.first refs.parameter)
        refs.base (store.read (.first refs.parameter))).trans base)
  change loaded.read (read refs.base) = _
  cases stored : loaded.read (read refs.base) with
  | canonicalResidue actual =>
    have same : actual.val = value.val := by
      simpa only [stored, CShape.Value.residueEncoding] using packed
    exact congrArg CShape.Value.canonicalResidue (Fin.ext same)

/-- The actual expanded option has the exact source order and no hidden selected operand. -/
lemma orderPrefix_order (refs : Refs ctx width)
    (spec : ClassicalAlgorithms.OrderRecovery.Spec width (2 * width))
    (source : ClassicalAlgorithms.OrderRecovery.Input spec) (store : Store ctx)
    (untouchedModulus : refs.base.key ∉ refs.modulus.storageKeys)
    (untouchedPhase : refs.base.key ∉ refs.phase.storageKeys)
    (modulus : store.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord)
    (base : (store.read refs.parameter).first.toNat = source.base.val)
    (phase : store.read refs.phase = .bits source.terminalBits) :
    ((orderPrefixStep (model := model) refs store).1.read (read refs.expandedOrder)) =
      CShape.unpackOption (OrderRecovery.Native.encodeOutput
        (ClassicalAlgorithms.OrderRecovery.recoverUnitOrder spec source)) := by
  let loaded := store.applyOp (packBase refs)
  have baseValue : loaded.read (read refs.base) = .canonicalResidue source.base :=
    base_after_load refs store source.base base
  have modulusValue : loaded.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord :=
    (Store.read_applyOp_of_not_mem_storageKeys store (packBase refs) refs.modulus
      untouchedModulus).trans modulus
  have phaseValue : loaded.read refs.phase = .bits source.terminalBits :=
    (Store.read_applyOp_of_not_mem_storageKeys store (packBase refs) refs.phase
      untouchedPhase).trans phase
  let recovered := (decoderStep (model := model) refs loaded).1
  have decoded := OrderRecovery.Native.Runtime.nativeRecovery_into_result (model := model)
    spec source refs.modulus (read refs.base) refs.phase refs.order loaded
    modulusValue baseValue phaseValue
  refine (Store.read_applyOp_output recovered (unpackOrder refs)).trans ?_
  exact congrArg CShape.unpackOption decoded

/-- Every recoverable phase outcome writes the true finite order into the actual guard input. -/
lemma orderPrefix_trueOrder {N x order : Nat} (refs : Refs ctx width)
    (bounds : RegisterBounds N width) (sourceOrder : OrderFinding.Input N x order)
    (baseFits : x < N) (store : Store ctx) (outcome : Fin (2 * width) → Bool)
    (untouchedModulus : refs.base.key ∉ refs.modulus.storageKeys)
    (untouchedPhase : refs.base.key ∉ refs.phase.storageKeys)
    (modulus : (store.read refs.modulus).toNat = N)
    (base : (store.read refs.parameter).first.toNat = x)
    (phase : store.read refs.phase = .bits outcome)
    (recoverable : OrderFinding.ShorSourceJoint.NativeRecoverableOutcome
      (ZMod.unitOfCoprime x sourceOrder.coprime) order outcome) :
    ((orderPrefixStep (model := model) refs store).1.read (read refs.expandedOrder)) =
      .product (.bit true)
        (.unsignedWord (ClassicalAlgorithms.OrderRecovery.candidateWord (2 * width) order)) := by
  let access : OrderFinding.ModExpOracleAccess N x (2 * width) width :=
    ⟨bounds.modulus_pos, bounds.register_fits⟩
  let spec := OrderFinding.ShorSourceJoint.recoverySpec sourceOrder access
  let original := OrderFinding.ShorSourceJoint.semanticInput sourceOrder access outcome
  have modulusWord : store.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord := by
    cases readValue : store.read refs.modulus with
    | unsignedWord value =>
      have sourceValue : spec.modulusSpec.extendedWord.val = N :=
        ClassicalAlgorithms.Modular.modulusSpec_extendedWord_val spec.modulusSpec
      have storedValue : value.val = N := by
        simpa only [readValue, CShape.Value.toNat] using modulus
      exact congrArg CShape.Value.unsignedWord (Fin.ext (storedValue.trans sourceValue.symm))
  have native := orderPrefix_order (model := model) refs spec original store
    untouchedModulus untouchedPhase modulusWord
    (by change _ = x % N; rw [Nat.mod_eq_of_lt baseFits]; exact base) phase
  rw [native, OrderFinding.ShorSourceJoint.recoverUnitOrder_eq_some_of_recoverableOutcome
    sourceOrder access (OrderFinding.ShorSourceJoint.order_fits_candidateWord
      sourceOrder (CapacityQuery.phase_bound bounds)) recoverable]
  rfl

/-- The actual decoder leaves every caller read outside its three destinations unchanged. -/
lemma orderPrefix_read_other (refs : Refs ctx width)
    (spec : ClassicalAlgorithms.OrderRecovery.Spec width (2 * width))
    (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (baseFree : refs.base.key ∉ observed.storageKeys)
    (orderFree : refs.order.key ∉ observed.storageKeys)
    (expandedFree : refs.expandedOrder.key ∉ observed.storageKeys)
    (baseModulus : refs.base.key ∉ refs.modulus.storageKeys)
    (storedModulus : store.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord) :
    ((orderPrefixStep (model := model) refs store).1.read observed) = store.read observed := by
  let loaded := store.applyOp (packBase refs)
  let decoded := (decoderStep (model := model) refs loaded).1
  have kept : loaded.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord :=
    (Store.read_applyOp_of_not_mem_storageKeys store (packBase refs) refs.modulus
      baseModulus).trans storedModulus
  have source := OrderRecovery.Native.Runtime.into_store_agrees (model := model) spec refs.modulus
    (read refs.base) refs.phase refs.order loaded kept
  have preserved : decoded.read observed = loaded.read observed := by
    change ((OrderRecovery.Native.Runtime.intoStep (model := model) refs.modulus
      (read refs.base) refs.phase refs.order loaded).1.read observed) = _
    rw [source]
    exact OrderRecovery.Native.nativeRecovery_into_read_other (model := model) spec
      (read refs.base) refs.phase refs.order observed orderFree loaded
  exact (Store.read_applyOp_of_not_mem_storageKeys decoded (unpackOrder refs)
    observed expandedFree).trans
      (preserved.trans (Store.read_applyOp_of_not_mem_storageKeys store (packBase refs)
        observed baseFree))

/-- The original stored base is still the exact canonical operand for the actual half power. -/
lemma orderPrefix_preserves_base (refs : Refs ctx width)
    (spec : ClassicalAlgorithms.OrderRecovery.Spec width (2 * width))
    (store : Store ctx) (value : Fin (2 ^ width))
    (orderFree : refs.order.key ∉ (read refs.base).storageKeys)
    (expandedFree : refs.expandedOrder.key ∉ (read refs.base).storageKeys)
    (baseModulus : refs.base.key ∉ refs.modulus.storageKeys)
    (storedModulus : store.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord)
    (storedBase : (store.read refs.parameter).first.toNat = value.val) :
    ((orderPrefixStep (model := model) refs store).1.read (read refs.base)) =
      .canonicalResidue value := by
  let loaded := store.applyOp (packBase refs)
  let decoded := (decoderStep (model := model) refs loaded).1
  have kept : loaded.read refs.modulus = .unsignedWord spec.modulusSpec.extendedWord :=
    (Store.read_applyOp_of_not_mem_storageKeys store (packBase refs) refs.modulus
      baseModulus).trans storedModulus
  have source := OrderRecovery.Native.Runtime.into_store_agrees (model := model) spec refs.modulus
    (read refs.base) refs.phase refs.order loaded kept
  have preserved : decoded.read (read refs.base) = loaded.read (read refs.base) := by
    change ((OrderRecovery.Native.Runtime.intoStep (model := model) refs.modulus
      (read refs.base) refs.phase refs.order loaded).1.read (read refs.base)) = _
    rw [source]
    exact OrderRecovery.Native.nativeRecovery_into_read_other (model := model) spec
      (read refs.base) refs.phase refs.order (read refs.base) orderFree loaded
  exact (Store.read_applyOp_of_not_mem_storageKeys decoded (unpackOrder refs)
    (read refs.base) expandedFree).trans (preserved.trans
      (base_after_load refs store value storedBase))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
