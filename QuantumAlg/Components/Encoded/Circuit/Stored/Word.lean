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
# A single ambient stored-word loader with real charged classical reads

The target is a real word in an arbitrary complete quantum frame. Each source
bit is copied by an actual BitWord instruction into an actual caller-supplied
writable bit, before the fixed X/identity selection. The scratch is explicitly
self-XOR cleared before and after the load. No source value generates Circuit
syntax. Callers must allocate/charge the scratch and prove its physical store
separation; the lower API does not claim an unallocated or restored dirty cell.
-/

namespace QuantumAlg.EncodedBit.StoredWordInput

noncomputable section

open QuantumAlg Execution EncodedBit GateSpec BinaryLabelEncoding

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {n : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : EncodedBit.Word encoding n)
  (input : CInputRef ctx (.unsignedWord n)) (scratch : CWriteRef ctx .bit)

abbrev model (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model services

/-- Only the declared actual full physical wires transport the quantum program. -/
def nativeAt (gates : List (GateSpec encoding)) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (programList physical .empty gates)

/-- A real classical instruction reads one source bit and writes the actual scratch. -/
def readOp (position : Fin n) : ClassicalOp .bit .bit ctx ctx :=
  .bit .copy ctx (.wordBitGet input position.rev) scratch

/-- Initialization and cleanup use an actual charged self-XOR instruction. -/
def clearOp : ClassicalOp (.product .bit .bit) .bit ctx ctx :=
  .bit .xor ctx
    (.product (.storage scratch.toCStorageRef) (.storage scratch.toCStorageRef)) scratch

/-- The two quantum arms exist before the real classical read is executed. -/
def bitCode (position : Fin n) : Circuit (model services) ctx ctx :=
  .seq (BitWord.instruction (readOp input scratch position))
    (.ifBit (.storage scratch.toCStorageRef)
      (.unitary (nativeAt physical sameWires [.x (target.bit position)]))
      (.unitary (nativeAt physical sameWires [])))

/-- Only the public position list determines this stored syntax. -/
def loadCode : List (Fin n) → Circuit (model services) ctx ctx
  | [] => .unitary (nativeAt physical sameWires [])
  | position :: rest =>
      .seq (bitCode physical sameWires target input scratch position) (loadCode rest)

/-- The caller-supplied scratch is explicitly cleared at both actual boundaries. -/
def code : Circuit (model services) ctx ctx :=
  .seq (BitWord.instruction (clearOp scratch))
    (.seq (loadCode physical sameWires target input scratch (List.finRange n))
      (BitWord.instruction (clearOp scratch)))

/-- Mathematical next Store of the actual copied bit, with its real native output path. -/
def readStep (position : Fin n) (store : Store ctx) :=
  BitWord.instructionStep (execution := model services) (readOp input scratch position) store

/-- Service-independent next Store of the same actual native copy. -/
def copiedStore (position : Fin n) (store : Store ctx) : Store ctx :=
  store.applyOp (readOp input scratch position)

/-- Service-independent next Store of the same actual native clear. -/
def clearedStore (store : Store ctx) : Store ctx := store.applyOp (clearOp scratch)

/-- The selected mathematical operator interprets fixed syntax; it creates no Circuit. -/
def bitSelected (position : Fin n) (store : Store ctx) :=
  if ((copiedStore input scratch position store).read
    (.storage scratch.toCStorageRef)).toBool then
    nativeAt physical sameWires [.x (target.bit position)] else
    nativeAt physical sameWires []

/-- Record the actual copy output and actual stored-bit arm, including the real next Store. -/
def bitRecord (position : Fin n) (store : Store ctx) : Store ctx ×
    (bitCode (services := services) physical sameWires target input scratch position).Path :=
  let copied := readStep (services := services) input scratch position store
  (copied.1, (copied.2, if (copied.1.read (.storage scratch.toCStorageRef)).toBool then
    Sum.inl () else Sum.inr ()))

/-- Each actual copy/selection keeps every full classical-quantum-reference block. -/
lemma bitCode_execute (position : Fin n)
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (bitCode physical sameWires target input scratch position).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((bitSelected physical sameWires target input scratch position entry.1).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := bitRecord physical sameWires target input scratch position entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  unfold bitCode
  rw [Circuit.execute_seq]
  erw [BitWord.bitWord_instruction_execute, Circuit.ifBitUnitary_execute]
  rw [ExecutionState.applyUnitary_mapClassical]
  dsimp only [State.mapHistory]
  simp only [ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Exact selected unitary, evaluated on each actual next Store after the paid copy. -/
def selectedLoad : (store : Store ctx) → List (Fin n) →
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout
  | _, [] => nativeAt physical sameWires []
  | store, position :: rest =>
      (bitSelected physical sameWires target input scratch position store).seq
        (selectedLoad (copiedStore input scratch position store) rest)

/-- Chronological finite paths preserve every native output and the real overwritten scratch. -/
def loadRecord : (positions : List (Fin n)) → Store ctx → Store ctx ×
    (loadCode (services := services) physical sameWires target input scratch positions).Path
  | [], store => (store, ())
  | position :: rest, store =>
      let first := bitRecord physical sameWires target input scratch position store
      let second := loadRecord rest first.1
      (second.1, (first.2, second.2))

/-- The entire fixed load has the same exact joint-state semantics as its actual paid steps. -/
lemma loadCode_execute (positions : List (Fin n))
    (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (loadCode physical sameWires target input scratch positions).execute environment Reference
        state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((selectedLoad physical sameWires target input scratch entry.1 positions).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := loadRecord physical sameWires target input scratch positions entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction positions generalizing Reference History with
  | nil =>
      exact (Circuit.execute_unitary environment state (nativeAt physical sameWires [])).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
  | cons position rest ih =>
      have actual := Circuit.execute_sequenceStoreUnitaryRecord
        (bitCode physical sameWires target input scratch position)
        (loadCode physical sameWires target input scratch rest)
        (bitRecord physical sameWires target input scratch position)
        (loadRecord physical sameWires target input scratch rest)
        (fun store => (bitSelected physical sameWires target input scratch position store).matrix
          environment.quantum)
        (fun store => (selectedLoad physical sameWires target input scratch store rest).matrix
          environment.quantum)
        environment (fun reference _ _ initial =>
          bitCode_execute physical sameWires target input scratch position environment
            reference initial)
        (fun reference _ _ initial => ih reference initial) Reference state
      simp only [loadCode, loadRecord, selectedLoad, Circuit.sequenceStoreRecord,
        UnitaryCircuit.seq_matrix] at actual ⊢
      exact actual

/-- Actual initialization/cleanup output and its complete native path. -/
def clearStep (store : Store ctx) :=
  BitWord.instructionStep (execution := model services) (clearOp scratch) store

/-- Interpret the fixed load after the actual initialization step. -/
def selected (store : Store ctx) :=
  selectedLoad physical sameWires target input scratch
    (clearedStore scratch store) (List.finRange n)

/-- Actual paths include initialization, every paid bit copy, every arm and final cleanup. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) physical sameWires target input scratch).Path :=
  let first := clearStep (services := services) scratch store
  let middle := loadRecord physical sameWires target input scratch (List.finRange n) first.1
  let last := clearStep (services := services) scratch middle.1
  (last.1, (first.2, (middle.2, last.2)))

/-- The complete initialized/cleaned loader preserves arbitrary joint CQ/reference blocks. -/
lemma code_execute (environment : (model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires target input scratch).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((selected physical sameWires target input scratch entry.1).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := record physical sameWires target input scratch entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  unfold code
  rw [Circuit.execute_seq]
  erw [BitWord.bitWord_instruction_execute]
  rw [Circuit.execute_seq]
  erw [loadCode_execute, BitWord.bitWord_instruction_execute]
  rw [ExecutionState.applyUnitary_mapClassical]
  dsimp only [State.mapHistory]
  simp only [ExecutionState.executionState_mapClassical_comp_instances]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Every supplied scratch value is actually overwritten by the charged self-XOR operation. -/
lemma clearStep_scratch (store : Store ctx) :
    ((clearStep (services := services) scratch store).1.read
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
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) physical sameWires target input scratch store).1.read
      (.storage scratch.toCStorageRef)).toBool = false :=
  clearStep_scratch (services := services) scratch _

/-- The paid copy really selects exactly the source bit read before that instruction. -/
lemma readStep_scratch (position : Fin n) (store : Store ctx) :
    ((readStep (services := services) input scratch position store).1.read
      (.storage scratch.toCStorageRef)).toBool =
        (store.read (.wordBitGet input position.rev)).toBool := by
  change ((store.applyOp (readOp input scratch position)).read
    (.storage (readOp input scratch position).outputRef.toCStorageRef)).toBool = _
  rw [Store.read_applyOp_output]
  rfl

/-- The actual paid read preserves every other original structural Store value. -/
lemma readStep_other (position : Fin n) (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape) (separate : scratch.key ∉ observed.storageKeys) :
    (readStep (services := services) input scratch position store).1.read observed =
      store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (readOp input scratch position) observed separate

lemma clearStep_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (clearStep (services := services) scratch store).1.read observed = store.read observed :=
  Store.read_applyOp_of_not_mem_storageKeys store (clearOp scratch) observed separate

/-- Every actual source-bit read is a real native classicalOperation before the selected gate. -/
lemma bitCode_eventTrace (position : Fin n)
    (path : (bitCode (services := services) physical sameWires target input scratch
      position).Path) :
    (bitCode physical sameWires target input scratch position).eventTrace path =
      [.classicalOperation (BitWord.selectedCoordinate (execution := model services)
        (readOp input scratch position).label)] ++
      (match path.2 with
        | Sum.inl _ => (nativeAt physical sameWires [.x (target.bit position)]).eventTrace
            BitWord.model services
        | Sum.inr _ => (nativeAt physical sameWires []).eventTrace BitWord.model services) := by
  change (BitWord.instruction (execution := model services)
    (readOp input scratch position)).eventTrace path.1 ++ _ = _
  rw [BitWord.bitWord_instruction_eventTrace]
  cases path.2 <;> rfl

end

end QuantumAlg.EncodedBit.StoredWordInput
