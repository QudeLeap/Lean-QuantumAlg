/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Paid fixed schedules selected by independently supplied stored bit references

Each public index stores one fixed native unitary and an identity arm. An
actual classical copy reads that index's source reference before selection.
Both scratch clears, every real arm path, original Store, Hidden state,
chronological History and arbitrary external Reference are retained.
The selected operator is a mathematical interpretation of fixed syntax.
-/

namespace QuantumAlg.EncodedBit.StoredBits

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
  (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)

abbrev model (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services

/-- A real classical instruction reads one source bit and writes the actual scratch. -/
def readOp (position : Fin n) : ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx (input position) scratch

/-- Initialization and cleanup use an actual charged self-XOR instruction. -/
def clearOp : ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx
    (.product (.storage scratch.toCStorageRef) (.storage scratch.toCStorageRef)) scratch

/-- The two quantum arms exist before the real classical read is executed. -/
def bitCode (position : Fin n) (allowAllocation : Bool := true) : Circuit (model services) ctx ctx
    allowAllocation :=
  .seq (BitWord.instruction (allowAllocation := allowAllocation) (readOp input scratch position))
    (.ifBit (.storage scratch.toCStorageRef)
      (.unitary (native position))
      (.unitary (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)))

/-- Only the public position list determines this stored syntax. -/
def loadCode : List (Fin n) → (allowAllocation : Bool := true) →
    Circuit (model services) ctx ctx allowAllocation
  | [], _ => .unitary (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)
  | position :: rest, allowAllocation =>
      .seq (bitCode (allowAllocation := allowAllocation) native input scratch position) (loadCode
          (allowAllocation := allowAllocation) rest)

/-- The caller-supplied scratch is explicitly cleared at both actual boundaries. -/
def code (allowAllocation : Bool := true) : Circuit (model services) ctx ctx allowAllocation :=
  .seq (BitWord.instruction (allowAllocation := allowAllocation) (clearOp scratch))
    (.seq (loadCode (allowAllocation := allowAllocation) native input scratch (List.finRange n))
      (BitWord.instruction (allowAllocation := allowAllocation) (clearOp scratch)))

/-- Mathematical next Store of the actual copied bit, with its real native output path. -/
def readStep (position : Fin n) (store : Store ctx) (allowAllocation : Bool := true) :=
  BitWord.instructionStep (allowAllocation := allowAllocation) (execution := model services) (readOp
      input scratch position) store

/-- Service-independent next Store of the same actual native copy. -/
def copiedStore (position : Fin n) (store : Store ctx) : Store ctx :=
  store.applyOp (readOp input scratch position)

/-- Service-independent next Store of the same actual native clear. -/
def clearedStore (store : Store ctx) : Store ctx := store.applyOp (clearOp scratch)

/-- The selected mathematical operator interprets fixed syntax; it creates no Circuit. -/
def bitSelected (position : Fin n) (store : Store ctx) :=
  if ((copiedStore input scratch position store).read
    (.storage scratch.toCStorageRef)).toBool then
    native position else
    UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout

/-- Record the actual copy output and actual stored-bit arm, including the real next Store. -/
def bitRecord (position : Fin n) (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (bitCode (allowAllocation := allowAllocation) (services := services) native input scratch
        position).Path :=
  let copied := readStep (allowAllocation := allowAllocation) (services := services) input scratch
      position store
  (copied.1, (copied.2, if (copied.1.read (.storage scratch.toCStorageRef)).toBool then
    Sum.inl () else Sum.inr ()))

/-- Each actual copy/selection keeps every full classical-quantum-reference block. -/
lemma bitCode_execute (position : Fin n)
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (allowAllocation : Bool := true)
        :
    (bitCode (allowAllocation := allowAllocation) native input scratch position).execute environment
        Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((bitSelected native input scratch position entry.1).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := bitRecord (allowAllocation := allowAllocation) native input scratch
                position entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  unfold bitCode
  rw [Circuit.execute_seq]
  erw [BitWord.bitWord_instruction_execute (allowAllocation := allowAllocation),
      Circuit.ifBitUnitary_execute]
  rw [ExecutionState.applyUnitary_mapClassical]
  dsimp only [State.mapHistory]
  simp only [ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Exact selected unitary, evaluated on each actual next Store after the paid copy. -/
def selectedLoad : (store : Store ctx) → List (Fin n) →
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout
  | _, [] => UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout
  | store, position :: rest =>
      (bitSelected native input scratch position store).seq
        (selectedLoad (copiedStore input scratch position store) rest)

/-- Chronological finite paths preserve every native output and the real overwritten scratch. -/
def loadRecord : (positions : List (Fin n)) → Store ctx → (allowAllocation : Bool := true) → Store
    ctx ×
    (loadCode (allowAllocation := allowAllocation) (services := services) native input scratch
        positions).Path
  | [], store, _ => (store, ())
  | position :: rest, store, allowAllocation =>
      let first := bitRecord (allowAllocation := allowAllocation) native input scratch position
          store
      let second := loadRecord (allowAllocation := allowAllocation) rest first.1
      (second.1, (first.2, second.2))

/-- The entire fixed schedule has the same exact joint-state semantics as its actual paid steps. -/
lemma loadCode_execute (positions : List (Fin n))
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (allowAllocation : Bool := true)
        :
    (loadCode (allowAllocation := allowAllocation) native input scratch positions).execute
        environment Reference
        state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((selectedLoad native input scratch entry.1 positions).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := loadRecord (allowAllocation := allowAllocation) native input scratch
                positions entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction positions generalizing Reference History with
  | nil =>
      exact (Circuit.execute_unitary environment state
        (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout)).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons position rest ih =>
      have actual := Circuit.execute_sequenceStoreUnitaryRecord
        (bitCode (allowAllocation := allowAllocation) native input scratch position)
        (loadCode (allowAllocation := allowAllocation) native input scratch rest)
        (bitRecord (allowAllocation := allowAllocation) native input scratch position)
        (loadRecord (allowAllocation := allowAllocation) native input scratch rest)
        (fun store => (bitSelected native input scratch position store).matrix
          environment.quantum)
        (fun store => (selectedLoad native input scratch store rest).matrix
          environment.quantum)
        environment (fun reference _ _ initial =>
          bitCode_execute (allowAllocation := allowAllocation) native input scratch position
              environment
            reference initial)
        (fun reference _ _ initial => ih reference initial) Reference state
      simp only [loadCode, loadRecord, selectedLoad, Circuit.sequenceStoreRecord,
        UnitaryCircuit.seq_matrix] at actual ⊢
      exact actual

/-- Actual initialization/cleanup output and its complete native path. -/
def clearStep (store : Store ctx) (allowAllocation : Bool := true) :=
  BitWord.instructionStep (allowAllocation := allowAllocation) (execution := model services)
      (clearOp scratch) store

/-- Interpret the fixed load after the actual initialization step. -/
def selected (store : Store ctx) :=
  selectedLoad native input scratch
    (clearedStore scratch store) (List.finRange n)

/-- Actual paths include initialization, every paid bit copy, every arm and final cleanup. -/
def record (store : Store ctx) (allowAllocation : Bool := true) : Store ctx ×
    (code (allowAllocation := allowAllocation) (services := services) native input scratch).Path :=
  let first := clearStep (allowAllocation := allowAllocation) (services := services) scratch store
  let middle := loadRecord (allowAllocation := allowAllocation) native input scratch (List.finRange
      n) first.1
  let last := clearStep (allowAllocation := allowAllocation) (services := services) scratch middle.1
  (last.1, (first.2, (middle.2, last.2)))

/-- The complete initialized/cleaned schedule preserves arbitrary joint CQ/reference blocks. -/
lemma code_execute (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (allowAllocation : Bool := true)
        :
    (code (allowAllocation := allowAllocation) native input scratch).execute environment Reference
        state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((selected native input scratch entry.1).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := record (allowAllocation := allowAllocation) native input scratch entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  unfold code
  rw [Circuit.execute_seq]
  erw [BitWord.bitWord_instruction_execute (allowAllocation := allowAllocation)]
  rw [Circuit.execute_seq]
  erw [loadCode_execute (allowAllocation := allowAllocation), BitWord.bitWord_instruction_execute
      (allowAllocation := allowAllocation)]
  rw [ExecutionState.applyUnitary_mapClassical]
  dsimp only [State.mapHistory]
  simp only [ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every supplied scratch value is actually overwritten by the charged self-XOR operation. -/
lemma clearStep_scratch (store : Store ctx) (allowAllocation : Bool := true) :
    ((clearStep (allowAllocation := allowAllocation) (services := services) scratch store).1.read
      (.storage scratch.toCStorageRef)).toBool = false := by
  change ((store.applyOp (clearOp scratch)).read
    (.storage (clearOp scratch).outputRef.toCStorageRef)).toBool = false
  rw [Store.read_applyOp_output]
  change (Resource.BitOpcode.xor.eval
    (.product (store.read (.storage scratch.toCStorageRef))
      (store.read (.storage scratch.toCStorageRef)))).toBool = false
  cases value : store.read (.storage scratch.toCStorageRef) with
  | bit flag => exact Bool.xor_self flag

/-- The full actual next Store has a zero scratch before the caller may close its lexical scope. -/
lemma record_scratch_zero (store : Store ctx) (allowAllocation : Bool := true) :
    ((record (allowAllocation := allowAllocation) (services := services) native input scratch
        store).1.read
      (.storage scratch.toCStorageRef)).toBool = false :=
  clearStep_scratch (allowAllocation := allowAllocation) (services := services) scratch _

/-- The paid copy really selects exactly the source bit read before that instruction. -/
lemma readStep_scratch (position : Fin n) (store : Store ctx) (allowAllocation : Bool := true) :
    ((readStep (allowAllocation := allowAllocation) (services := services) input scratch position
        store).1.read
      (.storage scratch.toCStorageRef)).toBool =
        (store.read (input position)).toBool := by
  change ((store.applyOp (readOp input scratch position)).read
    (.storage (readOp input scratch position).outputRef.toCStorageRef)).toBool = _
  rw [Store.read_applyOp_output]
  rfl

/-- The actual paid read preserves every other original structural Store value. -/
lemma readStep_other (position : Fin n) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys)
        (allowAllocation : Bool := true) :
    (readStep (allowAllocation := allowAllocation) (services := services) input scratch position
        store).1.read observed =
      store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (readOp input scratch position) observed separate

lemma clearStep_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (clearStep (allowAllocation := allowAllocation) (services := services) scratch store).1.read
        observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (clearOp scratch) observed separate

/-- Every actual source-bit read is a real native classicalOperation before the selected gate. -/
lemma bitCode_eventTrace {allowAllocation : Bool} (position : Fin n)
    (path : (bitCode (allowAllocation := allowAllocation) (services := services) native input
        scratch
      position).Path) :
    (bitCode (allowAllocation := allowAllocation) native input scratch position).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model services)
        (readOp input scratch position).label)] ++
      (match path.2 with
        | Sum.inl _ => (native position).eventTrace
            BitWord.model services
        | Sum.inr _ =>
            (UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout).eventTrace
              BitWord.model services) := by
  change (BitWord.instruction (allowAllocation := allowAllocation) (execution := model services)
    (readOp input scratch position)).eventTrace path.1 ++ _ = _
  rw [BitWord.bitWord_instruction_eventTrace (allowAllocation := allowAllocation)]
  cases path.2 <;> rfl

/-- Paid copies retain every source read whose actual key is outside scratch. -/
lemma copiedStore_other (position : Fin n) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys) :
    (copiedStore input scratch position store).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (readOp input scratch position) observed separate

lemma clearedStore_other (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys) :
    (clearedStore scratch store).read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (clearOp scratch) observed separate

/-- Every previous Store read outside the one scratch key survives the complete actual record. -/
lemma loadRecord_other (positions : List (Fin n)) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys)
        (allowAllocation : Bool := true) :
    (loadRecord (allowAllocation := allowAllocation) (services := services) native input scratch
        positions store).1.read observed =
      store.read observed := by
  induction positions generalizing store with
  | nil => rfl
  | cons position rest ih =>
      change (loadRecord (allowAllocation := allowAllocation) (services := services) native input
          scratch rest
        (copiedStore input scratch position store)).1.read observed = _
      rw [ih, copiedStore_other input scratch position store observed separate]

lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) (allowAllocation : Bool := true) :
    (record (allowAllocation := allowAllocation) (services := services) native input scratch
        store).1.read observed =
      store.read observed := by
  change (clearedStore scratch ((loadRecord (allowAllocation := allowAllocation) (services :=
      services) native input scratch
    (List.finRange n) (clearedStore scratch store)).1)).read observed = _
  rw [clearedStore_other scratch _ observed separate,
    loadRecord_other (allowAllocation := allowAllocation) native input scratch _ _ observed
        separate,
    clearedStore_other scratch store observed separate]

/-- Interpret each fixed native arm using the original stored input, only in mathematics. -/
def originalSelected (store : Store ctx) : List (Fin n) →
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout
  | [] => .identity AlgorithmGate.model .empty ctx.quantumLayout
  | position :: rest =>
      (if (store.read (input position)).toBool then native position else
        UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout).seq
          (originalSelected store rest)

lemma bitSelected_original (position : Fin n) (store : Store ctx) :
    bitSelected native input scratch position store =
      if (store.read (input position)).toBool then native position else
        UnitaryCircuit.identity AlgorithmGate.model .empty ctx.quantumLayout := by
  have copied := readStep_scratch (services := .empty) input scratch position store
  change ((copiedStore input scratch position store).read
    (.storage scratch.toCStorageRef)).toBool = _ at copied
  unfold bitSelected
  rw [copied]

lemma originalSelected_store_congr (positions : List (Fin n)) (first second : Store ctx)
    (same : ∀ index, first.read (input index) = second.read (input index)) :
    originalSelected native input first positions =
      originalSelected native input second positions := by
  induction positions with
  | nil => rfl
  | cons position rest ih => rw [originalSelected, originalSelected, same position, ih]

/-- Source-key separation links the paid stateful schedule to its actual original inputs. -/
lemma selectedLoad_original (positions : List (Fin n)) (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (input index).storageKeys) :
    selectedLoad native input scratch store positions =
      originalSelected native input store positions := by
  induction positions generalizing store with
  | nil => rfl
  | cons position rest ih =>
      rw [selectedLoad, bitSelected_original, ih, originalSelected]
      congr 1
      apply originalSelected_store_congr
      intro index
      exact copiedStore_other input scratch position store (input index) (separate index)

lemma selected_original (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (input index).storageKeys) :
    selected native input scratch store =
      originalSelected native input store (List.finRange n) := by
  rw [selected, selectedLoad_original native input scratch _ _ separate]
  apply originalSelected_store_congr
  intro index
  exact clearedStore_other scratch store (input index) (separate index)

/-- The full CQ equation is expressed using original data and complete real chronological paths. -/
lemma code_execute_original
    (separate : ∀ index, scratch.key ∉ (input index).storageKeys)
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (allowAllocation : Bool := true)
        :
    (code (allowAllocation := allowAllocation) native input scratch).execute environment Reference
        state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((originalSelected native input entry.1 (List.finRange n)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := record (allowAllocation := allowAllocation) native input scratch entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  rw [code_execute (allowAllocation := allowAllocation)]
  simp_rw [selected_original native input scratch _ separate]

end

end QuantumAlg.EncodedBit.StoredBits
