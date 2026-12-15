/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Reference
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary
import all QuantumAlg.Core.Base.Gate.BasisAction
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix
import all QuantumAlg.Core.Execution.Classical.Workspace.Prefix.Embedding
import all QuantumAlg.Core.Execution.Classical.Workspace.Record.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Union
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Context.Permutation.References
import all QuantumAlg.Core.Execution.Context.Relabeling.References
import all QuantumAlg.Core.Execution.Context.Union.References
import all QuantumAlg.Core.Execution.Instrument.WorkspacePrefix
import all QuantumAlg.Core.Execution.Measurement.Cells.Frame
import all QuantumAlg.Core.Execution.Selected.Bit
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Storage.Finite
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Execution
import all QuantumAlg.Primitives.MAU.Exponentiation.Gidney.Measured.Runtime.Power.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Construction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Observation
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Seed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.EncodedPower
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Program
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Record
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Components
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Stage.Tail

/-! # Actual runtime preparation record -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
noncomputable section
open scoped BigOperators
open Execution ClassicalWorkspace
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open NormalizedVector EncodedBit.MeasuredUncompute
open MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Exponentiation.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq

def seedClassicalRecord {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store (SeedCtx ctx width)) :
    Store (SeedCtx ctx width) × (seedClassical width modulus).Path :=
  Circuit.sequenceStoreRecord
    (BitWord.instruction (execution := Model) (seedIncrement ctx width))
    (BitWord.instruction (execution := Model) (seedEqual width modulus))
    (BitWord.instructionStep (execution := Model) (seedIncrement ctx width))
    (BitWord.instructionStep (execution := Model) (seedEqual width modulus)) store

lemma seedClassical_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (SeedCtx ctx width) Reference (Model.HiddenState × History)) :
    (seedClassical width modulus).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := seedClassicalRecord width modulus entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) := by
  exact Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := Model) (seedIncrement ctx width))
    (BitWord.instruction (execution := Model) (seedEqual width modulus)) environment
    (BitWord.instructionStep (execution := Model) (seedIncrement ctx width))
    (BitWord.instructionStep (execution := Model) (seedEqual width modulus))
    (fun _ _ _ state => BitWord.bitWord_instruction_execute (seedIncrement ctx width)
      environment state)
    (fun _ _ _ state => BitWord.bitWord_instruction_execute (seedEqual width modulus)
      environment state) Reference state

def seedEntered {ctx : RuntimeCtx .quantum} (width : Nat) (store : Store ctx) :
    Store (SeedCtx ctx width) :=
  (Row.entered store (width + 1)).pushWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh

lemma seedOne_value {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    ((seedClassicalRecord width modulus (seedEntered width store)).1.read
      (.storage (seedOne ctx width).toCStorageRef)).toNat = 1 := by
  change 1 % 2 ^ (width + 1) = 1
  exact Nat.mod_eq_of_lt (by
    simp only [pow_succ]
    have := Nat.two_pow_pos width
    omega)

lemma seedUnder_entered {ctx : RuntimeCtx .quantum} (width : Nat) {shape : CShape}
    (ref : CInputRef ctx shape) (store : Store ctx) :
    (seedEntered width store).read (seedUnder width ref) = store.read ref :=
  (Store.read_pushWorkspace_underWorkspace (Row.entered store (width + 1))
    (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh (Row.underWeight ref (width + 1))).trans
    (Store.read_pushWorkspace_underWorkspace store ctx.canonicalFreshKey
      (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh ref)

lemma seedIncrement_read {ctx : RuntimeCtx .quantum} (width : Nat) {shape : CShape}
    (ref : CInputRef ctx shape) (store : Store ctx) :
    ((seedEntered width store).applyOp (seedIncrement ctx width)).read (seedUnder width ref) =
      store.read ref := by
  have separate : (seedIncrement ctx width).outputRef.key ∉
      (seedUnder width ref).storageKeys := by
    change ctx.canonicalFreshKey ∉
      ((Row.underWeight ref (width + 1)).underWorkspace
        (SeedOneCtx ctx width).canonicalFreshKey .bit
        (SeedOneCtx ctx width).canonicalFreshKey_fresh).storageKeys
    rw [CInputRef.storageKeys_underWorkspace]
    exact Row.row_weight_fresh ref
  exact (Store.read_applyOp_of_not_mem_storageKeys _ _ _ separate).trans
    (seedUnder_entered width ref store)

lemma seedFlag_value {ctx : RuntimeCtx .quantum} (width : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store ctx) :
    (seedClassicalRecord width modulus (seedEntered width store)).1.read
      (.storage (seedFlag ctx width).toCStorageRef) =
      .bit (decide ((store.read modulus).toNat = 1)) := by
  change CShape.Value.bit (decide
    ((((seedEntered width store).applyOp (seedIncrement ctx width)).read
      (seedUnder width modulus)).toNat = 1 % 2 ^ (width + 1))) = _
  rw [seedIncrement_read width modulus store]
  rw [Nat.mod_eq_of_lt (show 1 < 2 ^ (width + 1) by
    simp only [pow_succ]
    have := Nat.two_pow_pos width
    omega)]

/-- Pair the unchanged Store with the complete fixed child of the paid seed flag. -/
def seedSelectRecord {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (store : Store (SeedCtx ctx width)) :
    Store (SeedCtx ctx width) × (seedSelect width sameWires).Path :=
  (store, if (store.read (.storage (seedFlag ctx width).toCStorageRef)).toBool then
    Sum.inl () else Sum.inr ())

lemma seedSelect_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (environment : Model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (SeedCtx ctx width) Reference (Model.HiddenState × History)) :
    (seedSelect width sameWires).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((seedArm width sameWires (entry.1.read (.storage
          (seedFlag ctx width).toCStorageRef))).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let next := seedSelectRecord width sameWires entry.1
          (next.1, (entry.2.1, (entry.2.2, next.2))) := by
  let input : CInputRef (SeedCtx ctx width) .bit :=
    .storage (seedFlag ctx width).toCStorageRef
  have executed := Circuit.ifBitUnitary_execute (allowAllocation := true) input
    (seedArm width sameWires (.bit true)) (seedArm width sameWires (.bit false)) environment state
  have operator (before : Store (SeedCtx ctx width)) :
      ((if (before.read input).toBool then seedArm width sameWires (.bit true)
         else seedArm width sameWires (.bit false)).matrix environment.quantum) =
        (seedArm width sameWires (before.read input)).matrix environment.quantum := by
    cases read : before.read input with
    | bit flag => cases flag <;> rfl
  simp only [operator] at executed
  refine executed.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

def seedBodyRecord {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (store : Store (SeedCtx ctx width)) :
    Store (SeedCtx ctx width) × (seedBody width sameWires modulus).Path :=
  Circuit.sequenceStoreRecord (seedClassical width modulus) (seedSelect width sameWires)
    (seedClassicalRecord width modulus) (seedSelectRecord width sameWires) store

def seedBodyAction {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (store : Store (SeedCtx ctx width)) : UnitaryOperator ctx.register :=
  (seedArm width sameWires ((seedClassicalRecord width modulus store).1.read
    (.storage (seedFlag ctx width).toCStorageRef))).matrix environment.quantum

/-- The two actual native writes precede the selected physical unitary on every full CQ block. -/
lemma seedBody_execute {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (SeedCtx ctx width) Reference (Model.HiddenState × History)) :
    (seedBody width sameWires modulus).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (seedBodyAction (ctx := ctx) width sameWires modulus environment entry.1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          let next := seedBodyRecord width sameWires modulus entry.1
          (next.1, (entry.2.1, (entry.2.2, next.2))) := by
  unfold seedBody
  rw [Circuit.execute_seq, seedSelect_execute, seedClassical_execute]
  rw [ExecutionState.applyUnitary_mapClassical]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Full genuine seed body blocks, with the same real record and chosen unitary. -/
def seedBodyInstrument {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    Instrument (seedBody width sameWires modulus) Unit environment where
  record store _ := seedBodyRecord width sameWires modulus store
  operator store _ := (seedBodyAction (ctx := ctx) width sameWires modulus environment store :
    HilbertOperator ctx.register)
  blocks := by
    intro Reference History _ state result
    have actual := congrArg
      (fun finished : State (SeedCtx ctx width) Reference
        (Model.HiddenState × (History × (seedBody width sameWires modulus).Path)) =>
        (finished.block result).matrix)
      (seedBody_execute width sameWires modulus environment Reference state)
    refine actual.trans ?_
    rw [ExecutionState.mapClassical_block_matrix]
    apply Finset.sum_congr rfl
    intro original _
    simp only [Fintype.sum_unique, ExecutionState.applyUnitary_block,
      DensityOperator.applyUnitary_matrix]
    exact Execution.ite_decisions _ _ _ _

def seedBodyActual {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    RecordedInstrument.Packed (seedBody width sameWires modulus) environment :=
  (seedBodyInstrument width sameWires modulus environment).recorded.pack

def seedScopesActual {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    RecordedInstrument.Packed (seedScopes width sameWires modulus) environment :=
  packedWorkspace ctx.canonicalFreshKey (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (packedWorkspace (SeedOneCtx ctx width).canonicalFreshKey .bit
      (SeedOneCtx ctx width).canonicalFreshKey_fresh
      (seedBodyActual width sameWires modulus environment))

lemma seedScopes_operator {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    let chosen := seedScopesActual width sameWires modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      (seedBodyAction (ctx := ctx) width sameWires modulus environment
        (seedEntered width original.1) : HilbertOperator ctx.register) := by
  intros
  rfl

lemma seedScopes_store {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    let chosen := seedScopesActual width sameWires modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  intros
  rfl

def seedActual {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (environment : Model.Environment) :
    RecordedInstrument.Packed (seedProgram width sameWires modulus) environment :=
  match width with
  | 0 => (MAU.Addition.Gidney.Measured.Runtime.Reduction.Capacity.identityInstrument
      environment).recorded.pack
  | w + 1 => seedScopesActual (w + 1) sameWires modulus environment

lemma seed_positive_operator {ctx : RuntimeCtx .quantum} (w : Nat)
    (sameWires : (Physical.qubits (w + 1)).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (w + 2))) (environment : Model.Environment) :
    let chosen := seedActual (w + 1) sameWires modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      if (original.1.read modulus).toNat = 1 then 1 else
        (unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
          (seedSource (w + 1))).matrix environment.quantum := by
  intro chosen original outcome
  have actual := seedScopes_operator (w + 1) sameWires modulus environment original outcome
  have evaluated : (seedBodyAction (ctx := ctx) (w + 1) sameWires modulus environment
      (seedEntered (w + 1) original.1) : HilbertOperator ctx.register) =
      if (original.1.read modulus).toNat = 1 then 1 else
        (unitaryOfEqualWires (Physical.qubits (w + 1)).toQuantum ctx.quantumLayout sameWires
          (seedSource (w + 1))).matrix environment.quantum := by
    unfold seedBodyAction
    rw [seedFlag_value]
    by_cases one : (original.1.read modulus).toNat = 1
    · simp only [seedArm, CShape.Value.toBool, one, decide_true, ite_true,
        UnitaryCircuit.identity_matrix]
      ext row column
      exact Execution.ite_decisions _ _ _ _
    · simp only [seedArm, CShape.Value.toBool, one, decide_false, Bool.false_eq_true,
        ite_false]
      rfl
  exact actual.trans evaluated

/-- The inner scope is the original literal bit scope of the actual loader. -/
abbrev seedNested {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :=
  Circuit.workspace (model := Model) (SeedOneCtx ctx width)
    (SeedOneCtx ctx width).canonicalFreshKey .bit
    (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus)

/-- Pop only the bit from the store genuinely returned by the paid body. -/
def seedInnerRecord {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :=
  Circuit.workspaceStoreRecord (model := Model) (SeedOneCtx ctx width).canonicalFreshKey
    .bit (SeedOneCtx ctx width).canonicalFreshKey_fresh (seedBody width sameWires modulus)
    (seedBodyRecord width sameWires modulus)

/-- Pop only the widened word after the actual complete inner bit scope returns. -/
def seedOuterRecord {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :=
  Circuit.workspaceStoreRecord (model := Model) ctx.canonicalFreshKey
    (.unsignedWord (width + 1)) ctx.canonicalFreshKey_fresh
    (seedNested width sameWires modulus) (seedInnerRecord width sameWires modulus)

/-- Keep the actual returned path together with the unchanged hidden and original history. -/
def seedHistory {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) {History : Type}
    (entry : Store ctx × (Model.HiddenState × History)) :
    Model.HiddenState × (History × (seedScopes width sameWires modulus).Path) :=
  (entry.2.1, (entry.2.2, (seedOuterRecord width sameWires modulus entry.1).2))

/-- Pure physical basis data in the same complete ordered wire frame. -/
def seedBasis {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (label : Physical.Registers width) : ctx.register.Index :=
  basisOfEqualWires (Physical.qubits width).toQuantum ctx.quantumLayout sameWires
    ((Physical.qubits width).basisEquiv.symm ((Physical.encoding width).encode label))

/-- The actual complete selected path accompanies the original hidden state and history. -/
def seedNontrivialHistory {ctx : RuntimeCtx .quantum} (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) {History : Type}
    (entry : Store ctx × (Model.HiddenState × History)) :
    Model.HiddenState × (History × (seedScopes width sameWires modulus).Path) :=
  (entry.2.1, (entry.2.2, (seedOuterRecord width sameWires modulus entry.1).2))

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation
