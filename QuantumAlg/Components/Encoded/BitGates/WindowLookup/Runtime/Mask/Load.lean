/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Invariant
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Classical.Pushforward
import Lean.Elab.Tactic.Omega

/-! # Materialize one actual table row in separately placed mask bits -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskLoad

noncomputable section

open Execution

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat} (source : CInputRef ctx (.unsignedWord width))
  (output : Fin width → CWriteRef ctx .bit)

private abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private def copyOp (index : Fin width) : ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx (RuntimeParity.wordBit source index) (output index)

private def copy (index : Fin width) : Circuit (Model oracles services) ctx ctx false :=
  BitWord.instruction (execution := Model oracles services) (copyOp source output index) false

private def copyRecord (index : Fin width) (store : Store ctx) :
    Store ctx × (copy (oracles := oracles) (services := services) source output index).Path :=
  BitWord.instructionStep (execution := Model oracles services) (copyOp source output index)
    store false

/-- Every supplied bit receives a real native copy from the original table row. -/
def code : Circuit (Model oracles services) ctx ctx false :=
  Circuit.forRange width (copy source output)

/-- The actual native copies record the complete final Store and every operation path. -/
def record (store : Store ctx) : Store ctx ×
    (code (oracles := oracles) (services := services) source output).Path :=
  Circuit.forRangeStoreRecord width (copy source output) (copyRecord source output) store

/-- No quantum operation is applied while materializing the actual selected table row. -/
lemma execute_record (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code source output).execute environment Reference state = state.mapClassical (fun entry =>
      let result := record (oracles := oracles) (services := services) source output entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  exact Circuit.execute_forRangeStoreRecord width (copy source output)
    environment (copyRecord source output)
    (fun index ref {_} _ current => by
      refine (BitWord.bitWord_instruction_execute (execution := Model oracles services)
        (copyOp source output index) environment (Reference := ref) current false).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl)
    Reference state

private lemma copy_range_resources {M : ExecutionModel} {C : RuntimeCtx M.kind}
    (count : Nat) (step : Fin count → Circuit M C C false)
    (one : ∀ index path, ((step index).eventTrace path).length = 1)
    (paid : ∀ index path, (step index).depth Resource.Event.classicalOperationWeight path = 1)
    (zero : ∀ index path, (step index).depth Resource.Event.quantumDuration path = 0)
    (path : (Circuit.forRange count step).Path) :
    ((Circuit.forRange count step).eventTrace path).length = count ∧
      (Circuit.forRange count step).depth Resource.Event.classicalOperationWeight path = count ∧
      (Circuit.forRange count step).depth Resource.Event.quantumDuration path = 0 := by
  induction count with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ count ih =>
      let tail := Circuit.forRange count (fun index => step index.succ)
      have remaining := ih _ (fun index => one index.succ) (fun index => paid index.succ)
        (fun index => zero index.succ) path.2
      refine ⟨?_, ?_, ?_⟩
      · change ((step 0).eventTrace path.1 ++ tail.eventTrace path.2).length = _
        rw [List.length_append, one 0, remaining.1, Nat.add_comm]
      · change (step 0).depth Resource.Event.classicalOperationWeight path.1 +
          tail.depth Resource.Event.classicalOperationWeight path.2 = _
        rw [paid 0, remaining.2.1, Nat.add_comm]
      · change (step 0).depth Resource.Event.quantumDuration path.1 +
          tail.depth Resource.Event.quantumDuration path.2 = _
        rw [zero 0, remaining.2.2]

/-- Each real copy contributes one native classical operation, including zero-width inputs. -/
lemma copy_resources (path : (code (oracles := oracles) (services := services)
  source output).Path) :
    ((code source output).eventTrace path).length = width ∧
      (code source output).depth Resource.Event.classicalOperationWeight path = width ∧
      (code source output).depth Resource.Event.quantumDuration path = 0 :=
  copy_range_resources width (copy source output) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) path

/-- Disjoint destinations retain the original row and represent its physical mask bit for bit. -/
lemma record_read (distinct : Function.Injective (fun index => (output index).key))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) (initial : Store ctx) :
    let final := (record (oracles := oracles) (services := services) source output initial).1
    final.read source = initial.read source ∧
      ∀ index, (final.read (.storage (output index).toCStorageRef)).toBool =
        (initial.read source).toNat.testBit index.val := by
  let invariant (processed : Nat) (current : Store ctx) : Prop :=
    current.read source = initial.read source ∧
      ∀ index : Fin width, index.val < processed →
        (current.read (.storage (output index).toCStorageRef)).toBool =
          (initial.read source).toNat.testBit index.val
  have advance (index : Fin width) (current : Store ctx) (prior : invariant index.val current) :
      invariant (index.val + 1)
        (copyRecord (oracles := oracles) (services := services) source output index current).1 := by
    change invariant (index.val + 1) (current.applyOp (copyOp source output index))
    have rowKept := Store.read_applyOp_of_not_mem_storageKeys current
      (copyOp source output index) source (separate index)
    refine ⟨rowKept.trans prior.1, ?_⟩
    intro position included
    by_cases same : position = index
    · subst position
      have written := congrArg (fun value : CShape.Value .bit => value.toBool)
        (Store.read_applyOp_output current (copyOp source output index))
      change ((current.applyOp (copyOp source output index)).read
        (.storage (output index).toCStorageRef)).toBool =
        (current.read (RuntimeParity.wordBit source index)).toBool at written
      rw [written, RuntimeParity.wordBit_read, prior.1]
    · have keyApart : (output index).key ∉
          (CInputRef.storage (output position).toCStorageRef).storageKeys := by
        simpa only [CInputRef.storageKeys, List.mem_singleton] using
          (fun equal => same (distinct equal).symm)
      rw [Store.read_applyOp_of_not_mem_storageKeys _ _ _ keyApart]
      have numberApart : position.val ≠ index.val := fun equal => same (Fin.ext equal)
      exact prior.2 position (by omega)
  have initialInvariant : invariant 0 initial := ⟨rfl, fun index smaller => (by omega)⟩
  have complete := Circuit.forRangeStoreRecord_invariant width (copy source output)
    (copyRecord (oracles := oracles) (services := services) source output)
    invariant advance initial initialInvariant
  exact ⟨complete.1, fun index => complete.2 index index.isLt⟩

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskLoad
