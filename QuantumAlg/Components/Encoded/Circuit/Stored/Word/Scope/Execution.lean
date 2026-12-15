/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Scope
import all QuantumAlg.Components.Encoded.BitGates.Parallel

/-! # Complete correlated execution of the same paid lexical word scope -/

namespace QuantumAlg.EncodedBit.StoredWordScope

noncomputable section

open QuantumAlg Execution GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n) (input : CInputRef ctx (.unsignedWord n))
  (key : StorageKey) (fresh : key ∉ ctx.keys)

/-- Interpret the fixed X arms using the original source; this is proof data, not syntax. -/
def loadOperator (store : Store (workCtx key fresh))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator (workCtx key fresh).register :=
  (StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh)
    (StoredWordInput.loadGateList target
      (StoredWordInput.storedWord (source input key fresh) store) (List.finRange n))).matrix
        environment

lemma loadRecord_word (store : Store (workCtx key fresh)) :
    StoredWordInput.storedWord (source input key fresh)
      (loadRecord (services := services) physical sameWires target input key fresh store).1 =
        StoredWordInput.storedWord (source input key fresh) store := by
  apply Fin.ext
  change ((loadRecord (services := services) physical sameWires target input key fresh
    store).1.read (input.underWorkspace key .bit fresh)).toNat = _
  rw [loadRecord_other]
  rfl

lemma loadOperator_record (store : Store (workCtx key fresh))
    (environment : OracleModel.empty.Interpretation) :
    loadOperator physical sameWires target input key fresh
        (loadRecord (services := services) physical sameWires target input key fresh store).1
        environment = loadOperator physical sameWires target input key fresh store environment := by
  unfold loadOperator
  rw [loadRecord_word]

/-- The true fixed native child is between two operators reading the same original word. -/
def operator (gates : List (GateSpec encoding)) (store : Store (workCtx key fresh))
    (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator (workCtx key fresh).register :=
  (loadOperator physical sameWires target input key fresh store environment *
    (native physical sameWires key fresh gates).matrix environment) *
      loadOperator physical sameWires target input key fresh store environment

private lemma scopeNative_append (first second : List (GateSpec encoding))
    (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh)
      (first ++ second)).matrix environment =
      (StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh)
        second).matrix environment *
      (StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh)
        first).matrix environment := by
  simp only [StoredWordInput.nativeAt, unitaryOfEqualWires_matrix,
    GateSpec.gateSpec_programList_append_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- The correlated operator is precisely the literal load/body/unload primitive word. -/
lemma operator_resolved (gates : List (GateSpec encoding)) (store : Store (workCtx key fresh))
    (environment : OracleModel.empty.Interpretation) :
    operator physical sameWires target input key fresh gates store environment =
      (StoredWordInput.nativeAt physical (scoped_wires physical sameWires key fresh)
        (StoredWordInput.loadGateList target
          (StoredWordInput.storedWord (source input key fresh) store) (List.finRange n) ++
        (gates ++ StoredWordInput.loadGateList target
          (StoredWordInput.storedWord (source input key fresh) store)
          (List.finRange n)))).matrix environment := by
  unfold operator loadOperator native
  rw [scopeNative_append physical sameWires key fresh,
    scopeNative_append physical sameWires key fresh]

/-- The word interpreted after lexical entry is exactly the original caller's stored input. -/
lemma entered_word (store : Store ctx) :
    StoredWordInput.storedWord (source input key fresh) (store.pushWorkspace key .bit fresh) =
      StoredWordInput.storedWord input store := by
  apply Fin.ext
  change ((store.pushWorkspace key .bit fresh).read
    (input.underWorkspace key .bit fresh)).toNat = _
  rw [Store.read_pushWorkspace_underWorkspace]
  rfl

lemma tail_execute (gates : List (GateSpec encoding))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (workCtx key fresh) Reference (services.HiddenState × History)) :
    (tail physical sameWires target input key fresh gates).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (loadOperator physical sameWires target input key fresh entry.1 environment.quantum *
          (native physical sameWires key fresh gates).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := tailRecord physical sameWires target input key fresh gates entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (native physical sameWires key fresh gates))
    (load physical sameWires target input key fresh)
    (fun store => (store, ())) (loadRecord physical sameWires target input key fresh)
    (fun _ => (native physical sameWires key fresh gates).matrix environment.quantum)
    (fun store => loadOperator physical sameWires target input key fresh store environment.quantum)
    environment (fun _ _ _ initial => by
      rw [Circuit.execute_unitary]
      exact ExecutionState.executionState_mapClassical_congr _ rfl)
    (fun reference _ _ initial => StoredWordInput.code_execute_original physical
      (scoped_wires physical sameWires key fresh) target (source input key fresh)
      (scratch key fresh) (source_separate input key fresh) environment reference initial)
    Reference state
  simp only [tail, tailRecord, Circuit.sequenceStoreRecord] at actual ⊢
  exact actual

/-- Every Store/Hidden/History/Reference block follows the actual chronological native path. -/
lemma body_execute (gates : List (GateSpec encoding))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State (workCtx key fresh) Reference (services.HiddenState × History)) :
    (body physical sameWires target input key fresh gates).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator physical sameWires target input key fresh gates entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := bodyRecord physical sameWires target input key fresh gates entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (load physical sameWires target input key fresh)
    (tail physical sameWires target input key fresh gates)
    (loadRecord physical sameWires target input key fresh)
    (tailRecord physical sameWires target input key fresh gates)
    (fun store => loadOperator physical sameWires target input key fresh store environment.quantum)
    (fun store => loadOperator physical sameWires target input key fresh store environment.quantum *
      (native physical sameWires key fresh gates).matrix environment.quantum)
    environment (fun reference _ _ initial => StoredWordInput.code_execute_original physical
      (scoped_wires physical sameWires key fresh) target (source input key fresh)
      (scratch key fresh) (source_separate input key fresh) environment reference initial)
    (fun reference _ _ initial => tail_execute physical sameWires target input key fresh gates
      environment reference initial) Reference state
  simp_rw [loadOperator_record physical sameWires target input key fresh] at actual
  simp only [body, hybridBody, bodyRecord, operator, Circuit.sequenceStoreRecord] at actual ⊢
  exact actual

/-- Real scratch entry, original-word quantum action and actual scratch removal preserve full CQ. -/
lemma code_execute (gates : List (GateSpec encoding))
    (environment : (StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires target input key fresh gates).execute environment Reference state =
      State.popWorkspace key .bit fresh
        (((state.pushWorkspace key .bit fresh).applyUnitary fun entry =>
          UnitaryOperator.prodTensor
            (operator physical sameWires target input key fresh gates entry.1 environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
              let result := bodyRecord physical sameWires target input key fresh gates entry.1
              (result.1, (entry.2.1, (entry.2.2, result.2))))) := by
  change (Circuit.workspace (model := StoredWordInput.model services) ctx key .bit fresh
    (body physical sameWires target input key fresh gates)).execute environment Reference state = _
  rw [Circuit.execute_workspace, body_execute]

end

end QuantumAlg.EncodedBit.StoredWordScope
