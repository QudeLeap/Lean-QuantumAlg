/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Recovery
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Execution
import all QuantumAlg.Core.Execution.Classical.Composition.Record

/-!
# The actual half-order power reads all three real stored operands

The native shift reads the result written by continued-fraction recovery.
The authorized modular-power executor consumes that exponent and the same
stored modulus and canonical base. Its full path and Reference survive.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {width : Nat}

private abbrev power (refs : Refs ctx width) : Circuit model ctx ctx :=
  Modular.NativePower.Runtime.into refs.modulus (read refs.base)
    (read refs.halfOrder) refs.halfPower

private abbrev powerStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (power (model := model) refs).Path :=
  Modular.NativePower.Runtime.intoStep refs.modulus (read refs.base)
    (read refs.halfOrder) refs.halfPower store

/-- The complete actual shift and native power record, with no forgotten source data. -/
def powerPrefixStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (powerPrefix (model := model) refs).Path :=
  Circuit.sequenceStoreRecord (BitWord.instruction (execution := model) (halveOrder refs))
    (power refs) (BitWord.instructionStep (execution := model) (halveOrder refs))
    (powerStep refs) store

/-- Every Reference block follows the same stored-input power chronology. -/
lemma powerPrefix_execute (refs : Refs ctx width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (powerPrefix (model := model) refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := powerPrefixStep (model := model) refs entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (halveOrder refs)) (power refs) environment
    (BitWord.instructionStep (execution := model) (halveOrder refs)) (powerStep refs)
    (fun _ _ _ initial => BitWord.bitWord_instruction_execute (halveOrder refs) environment initial)
    (fun reference _ _ initial => Modular.NativePower.Runtime.nativePower_into_execute
      (environment := environment) refs.modulus (read refs.base) (read refs.halfOrder)
      refs.halfPower reference initial) Reference state

/-- The actual half power is the original modular exponent evaluated at the recovered order. -/
lemma powerPrefix_result (refs : Refs ctx width)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (sourceBase : ClassicalAlgorithms.Modular.Residue spec)
    (order : Fin (2 ^ orderWidth width)) (store : Store ctx)
    (modulusFree : refs.halfOrder.key ∉ refs.modulus.storageKeys)
    (baseFree : refs.halfOrder.key ∉ (read refs.base).storageKeys)
    (storedModulus : store.read refs.modulus = .unsignedWord spec.extendedWord)
    (storedBase : store.read (read refs.base) = .canonicalResidue sourceBase.toWord)
    (storedOrder : store.read (.second (read refs.expandedOrder)) = .unsignedWord order) :
    ((powerPrefixStep (model := model) refs store).1.read (read refs.halfPower)).toNat =
      sourceBase.val ^ (order.val / 2) % spec.modulus := by
  let shifted := store.applyOp (halveOrder refs)
  let half : Fin (2 ^ orderWidth width) :=
    ⟨order.val / 2, (Nat.div_le_self _ _).trans_lt order.isLt⟩
  let input : ClassicalAlgorithms.Modular.Pow.Input spec (orderWidth width) :=
    ⟨sourceBase, half⟩
  have modulusRead : shifted.read refs.modulus = .unsignedWord spec.extendedWord :=
    (Store.read_applyOp_of_not_mem_storageKeys store (halveOrder refs) refs.modulus
      modulusFree).trans storedModulus
  have baseRead : shifted.read (read refs.base) = .canonicalResidue sourceBase.toWord :=
    (Store.read_applyOp_of_not_mem_storageKeys store (halveOrder refs) (read refs.base)
      baseFree).trans storedBase
  have exponentRead : shifted.read (read refs.halfOrder) = .unsignedWord half := by
    refine (Store.read_applyOp_output store (halveOrder refs)).trans ?_
    change CShape.wordShiftRight (orderWidth width)
      (store.read (.second (read refs.expandedOrder))) = _
    rw [storedOrder]
    apply congrArg CShape.Value.unsignedWord
    apply Fin.ext
    exact Nat.mod_eq_of_lt half.isLt
  exact Modular.NativePower.Runtime.nativePower_into_toNat (model := model) spec refs.modulus
    (read refs.base) (read refs.halfOrder) refs.halfPower shifted input
    ⟨modulusRead, baseRead, exponentRead⟩

/-- The real power stage preserves every read outside the shift and modular-power destinations. -/
lemma powerPrefix_read_other (refs : Refs ctx width) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (halfFree : refs.halfOrder.key ∉ observed.storageKeys)
    (powerFree : refs.halfPower.key ∉ observed.storageKeys) :
    ((powerPrefixStep (model := model) refs store).1.read observed) = store.read observed := by
  let shifted := store.applyOp (halveOrder refs)
  exact (Modular.NativePower.Runtime.nativePower_into_read_other (model := model)
    refs.modulus (read refs.base) (read refs.halfOrder) refs.halfPower shifted observed
    powerFree).trans (Store.read_applyOp_of_not_mem_storageKeys store (halveOrder refs)
    observed halfFree)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityRecovery
