/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Syntax
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits

/-! # Actual paid native-chunk execution with complete Store, Path, History and Reference -/

namespace QuantumAlg.EncodedBit.StoredNative

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (inputs : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

/-- A source position chooses one already stored native word, only in mathematics. -/
def chosen {n : Nat} (chunks : Fin n → List (GateSpec encoding))
    (inputs : Fin n → CInputRef ctx .bit) (store : Store ctx) :
    List (Fin n) → List (GateSpec encoding)
  | [] => []
  | index :: rest =>
      (if (store.read (inputs index)).toBool then chunks index else []) ++
        chosen chunks inputs store rest

private lemma empty_native_matrix (environment : OracleModel.empty.Interpretation) :
    (StoredWordInput.nativeAt physical sameWires ([] : List (GateSpec encoding))).matrix
      environment = 1 := by
  simp only [StoredWordInput.nativeAt, programList, unitaryOfEqualWires_matrix,
    UnitaryCircuit.identity_matrix, UnitaryOperator.unitaryOperator_reindex_one]

/-- Selected stored syntax has the exact ordered original-data native gate word. -/
lemma selected_matrix {n : Nat} (chunks : Fin n → List (GateSpec encoding))
    (inputs : Fin n → CInputRef ctx .bit) (store : Store ctx) (positions : List (Fin n))
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.originalSelected
      (fun index => StoredWordInput.nativeAt physical sameWires (chunks index))
      inputs store positions).matrix environment =
      (StoredWordInput.nativeAt physical sameWires
        (chosen chunks inputs store positions)).matrix environment := by
  induction positions with
  | nil =>
      simp only [StoredBits.originalSelected, chosen, UnitaryCircuit.identity_matrix,
        empty_native_matrix]
  | cons index rest ih =>
      rw [StoredBits.originalSelected, chosen]
      cases (store.read (inputs index)).toBool <;>
        simp [UnitaryCircuit.seq_matrix, ih,
          StoredWordInput.nativeAt_append_matrix]

/-- One actual paid optional native chunk, with both real scratch clears. -/
def optionalCode (gates : List (GateSpec encoding)) (input : CInputRef ctx .bit)
    (scratch : CWriteRef ctx .bit) (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  StoredBits.code (allowAllocation := allowAllocation) (fun _ : Fin 1 => StoredWordInput.nativeAt
    physical sameWires gates)
    (fun _ => input) scratch

/-- Preserve the complete real copy/clear path and actual overwritten scratch. -/
def optionalRecord (gates : List (GateSpec encoding)) (input : CInputRef ctx .bit)
    (scratch : CWriteRef ctx .bit) (store : Store ctx)
    (allowAllocation : Bool := true) : Store ctx ×
    (optionalCode (allowAllocation := allowAllocation) (services := services) physical sameWires
      gates input scratch).Path :=
  StoredBits.record (allowAllocation := allowAllocation) (fun _ : Fin 1 =>
    StoredWordInput.nativeAt physical sameWires gates)
    (fun _ => input) scratch store

/-- Mathematical operator of this existing actual paid chunk. -/
def optionalOperator (gates : List (GateSpec encoding)) (input : CInputRef ctx .bit)
    (scratch : CWriteRef ctx .bit) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  (StoredBits.selected (fun _ : Fin 1 => StoredWordInput.nativeAt physical sameWires gates)
    (fun _ => input) scratch store).matrix environment

/-- The actual paid optional operator is exactly its source-selected old native chunk. -/
lemma optional_matrix (gates : List (GateSpec encoding)) (input : CInputRef ctx .bit)
    (scratch : CWriteRef ctx .bit) (store : Store ctx)
    (separate : scratch.key ∉ input.storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    optionalOperator physical sameWires gates input scratch store environment =
      (StoredWordInput.nativeAt physical sameWires
        (if (store.read input).toBool then gates else [])).matrix environment := by
  unfold optionalOperator
  rw [StoredBits.selected_original _ _ _ _ (fun _ => separate), selected_matrix]
  simp [chosen, List.finRange_succ]

/-- A fixed native word or the existing actual paid bit-copy and two-clear schedule. -/
def atomCode (chunk : Chunk encoding n) (allowAllocation : Bool := true) :
    Circuit (StoredBits.model services) ctx ctx allowAllocation :=
  match chunk.selector with
  | none => .unitary (StoredWordInput.nativeAt physical sameWires chunk.gates)
  | some index => optionalCode (allowAllocation := allowAllocation) physical sameWires chunk.gates
      (inputs index) scratch

/-- Every actual optional path is retained beside the real final scratch Store. -/
def atomRecord (chunk : Chunk encoding n) (store : Store ctx)
    (allowAllocation : Bool := true) : Store ctx ×
    (atomCode (allowAllocation := allowAllocation) (services := services) physical sameWires
      inputs scratch chunk).Path :=
  match chunk with
  | ⟨none, _gates⟩ => (store, ())
  | ⟨some index, gates⟩ => optionalRecord (allowAllocation := allowAllocation) physical sameWires
    gates
      (inputs index) scratch store

/-- Native operator of the actual atom, including its real scratch read after copy. -/
def atomOperator (chunk : Chunk encoding n) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  match chunk.selector with
  | none => (StoredWordInput.nativeAt physical sameWires chunk.gates).matrix environment
  | some index => optionalOperator physical sameWires chunk.gates
      (inputs index) scratch store environment

/-- Compile each static chunk once; no source value constructs a Circuit. -/
def code : List (Chunk encoding n) → (allowAllocation : Bool := true) →
    Circuit (StoredBits.model services) ctx ctx allowAllocation
  | [], _ => .unitary (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)
  | chunk :: rest, allowAllocation => .seq (atomCode (allowAllocation := allowAllocation) physical
    sameWires inputs scratch chunk)
      (code (allowAllocation := allowAllocation) rest)

/-- Exact complete chronological paths compose on the actual intermediate Store. -/
def record : (chunks : List (Chunk encoding n)) → Store ctx →
    (allowAllocation : Bool := true) → Store ctx ×
    (code (allowAllocation := allowAllocation) (services := services) physical sameWires inputs
      scratch chunks).Path
  | [], store, _ => (store, ())
  | chunk :: rest, store, allowAllocation => Circuit.sequenceStoreRecord
      (atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch chunk)
      (code (allowAllocation := allowAllocation) physical sameWires inputs scratch rest)
      (atomRecord (allowAllocation := allowAllocation) (services := services) physical sameWires
        inputs scratch chunk)
      (record (allowAllocation := allowAllocation) rest) store

/-- Compose the actual atom operators on their genuine incoming Store. -/
def operator : List (Chunk encoding n) → Store ctx →
    OracleModel.empty.Interpretation → (allowAllocation : Bool := true) →
    UnitaryOperator ctx.register
  | [], _, _, _ => 1
  | chunk :: rest, store, environment, allowAllocation =>
      operator (allowAllocation := allowAllocation) rest (atomRecord (allowAllocation :=
        allowAllocation) (services := services) physical sameWires inputs scratch
        chunk store).1 environment *
      atomOperator physical sameWires inputs scratch chunk store environment

/-- Arbitrary Store, hidden data, prior History, reference and subnormalized CQ are preserved. -/
lemma atom_execute (chunk : Chunk encoding n)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch
      chunk).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (atomOperator physical sameWires inputs scratch chunk entry.1 environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := atomRecord (allowAllocation := allowAllocation) (services := services)
            physical sameWires inputs scratch
            chunk entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none =>
          simp only [atomCode, atomOperator, atomRecord, Circuit.execute_unitary]
          exact ExecutionState.executionState_mapClassical_congr _ rfl
      | some index =>
          exact StoredBits.code_execute (allowAllocation := allowAllocation)
            (fun _ : Fin 1 => StoredWordInput.nativeAt physical sameWires gates)
            (fun _ => inputs index) scratch environment Reference state

/-- The complete fixed recursion retains every actual Path rather than erasing copied outcomes. -/
lemma code_execute (chunks : List (Chunk encoding n))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code (allowAllocation := allowAllocation) physical sameWires inputs scratch chunks).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (operator (allowAllocation := allowAllocation) (services := services) physical sameWires
          inputs scratch chunks
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := record (allowAllocation := allowAllocation) (services := services)
            physical sameWires inputs scratch
            chunks entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction chunks generalizing Reference History with
  | nil =>
      simp only [code, operator, record, Circuit.execute_unitary,
        UnitaryCircuit.identity_matrix]
      exact ExecutionState.executionState_mapClassical_congr _ rfl
  | cons chunk rest ih =>
      exact Circuit.execute_sequenceStoreUnitaryRecord
        (atomCode (allowAllocation := allowAllocation) physical sameWires inputs scratch chunk)
        (code (allowAllocation := allowAllocation) physical sameWires inputs scratch rest)
        (atomRecord (allowAllocation := allowAllocation) (services := services) physical sameWires
          inputs scratch chunk)
        (record (allowAllocation := allowAllocation) (services := services) physical sameWires
          inputs scratch rest)
        (fun store => atomOperator physical sameWires inputs scratch chunk store
          environment.quantum)
        (fun store => operator (allowAllocation := allowAllocation) (services := services)
          physical sameWires inputs scratch rest
          store environment.quantum) environment
        (fun reference _ _ initial => atom_execute (allowAllocation := allowAllocation) physical
          sameWires inputs scratch chunk
          environment reference initial)
        (fun reference _ _ initial => ih reference initial) Reference state

/-- A chunk changes only the real scratch, even when the source aliases another source position. -/
lemma atom_record_other (chunk : Chunk encoding n) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (atomRecord (allowAllocation := allowAllocation) (services := services) physical sameWires
      inputs scratch chunk store).1.read
      observed = store.read observed := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none => rfl
      | some index =>
          exact StoredBits.record_other (allowAllocation := allowAllocation)
            (fun _ : Fin 1 => StoredWordInput.nativeAt physical sameWires gates)
            (fun _ => inputs index) scratch store observed separate

/-- All original structural source references survive the entire paid recursion. -/
lemma record_other (chunks : List (Chunk encoding n)) (store : Store ctx)
    {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (record (allowAllocation := allowAllocation) (services := services) physical sameWires inputs
      scratch chunks store).1.read
      observed = store.read observed := by
  induction chunks generalizing store with
  | nil => rfl
  | cons chunk rest ih =>
      change (record (allowAllocation := allowAllocation) (services := services) physical
        sameWires inputs scratch rest
        (atomRecord (allowAllocation := allowAllocation) (services := services) physical sameWires
          inputs scratch chunk store).1).1.read
          observed = _
      rw [ih, atom_record_other (allowAllocation := allowAllocation) physical sameWires inputs
        scratch chunk store observed separate]

/-- Selection depends only on actual preserved source reads. -/
lemma word_congr (chunks : List (Chunk encoding n)) (first second : Store ctx)
    (same : ∀ index, first.read (inputs index) = second.read (inputs index)) :
    word inputs chunks first = word inputs chunks second := by
  simp only [word, selected, same]

/-- Each actual paid atom has the original source-selected native word in the original order. -/
lemma atom_matrix (chunk : Chunk encoding n) (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (inputs index).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    atomOperator physical sameWires inputs scratch chunk store environment =
      (StoredWordInput.nativeAt physical sameWires (selected inputs chunk store)).matrix
        environment := by
  cases chunk with
  | mk selector gates =>
      cases selector with
      | none => rfl
      | some index =>
          exact optional_matrix physical sameWires gates
            (inputs index) scratch store (separate index) environment

/-- Paid recursion has the literal selected native word from the original Store. -/
lemma operator_matrix (chunks : List (Chunk encoding n)) (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (inputs index).storageKeys)
    (environment : OracleModel.empty.Interpretation) (allowAllocation : Bool := true) :
    operator (allowAllocation := allowAllocation) (services := services) physical sameWires inputs
      scratch chunks store
      environment =
      (StoredWordInput.nativeAt physical sameWires (word inputs chunks store)).matrix
        environment := by
  induction chunks generalizing store with
  | nil =>
      simp only [operator, word, List.flatMap_nil]
      exact (empty_native_matrix physical sameWires environment).symm
  | cons chunk rest ih =>
      rw [operator, ih, atom_matrix physical sameWires inputs scratch chunk store separate]
      rw [word_congr inputs rest _ store (fun index =>
        atom_record_other (allowAllocation := allowAllocation) physical sameWires inputs scratch
          chunk store (inputs index)
          (separate index))]
      exact (StoredWordInput.nativeAt_append_matrix physical sameWires
        (selected inputs chunk store) (word inputs rest store) environment).symm

end

end QuantumAlg.EncodedBit.StoredNative
