/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Tail.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Carry.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Selected.FiniteUnitary

/-!
# Full actual phase/carry tail execution and chronological read records

All existing source and outcome cells remain unchanged through this tail.
Each selected phase and native carry arm is retained in the actual path.
The theorem-side native product reads the same real Store; it is not an
argument to the runtime constructor. Arbitrary hidden state, prior history,
external Reference and subnormalized input mass remain in the full equation.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private def ReadOnly
    (body : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (chosen : Store ctx → UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (record : Store ctx → body.Path) : Prop :=
  ∀ (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
    services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    body.execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((chosen entry.1).matrix environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2, record entry.1))))

private lemma readOnly_fixed
    (program : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout) :
    ReadOnly (operations := operations) (services := services)
      (.unitary program) (fun _ => program) (fun _ => ()) := by
  intro environment reference history _ state
  exact (Circuit.execute_unitary environment state program).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma readOnly_id : ReadOnly (oracles := oracles) (operations := operations)
    (services := services)
    (Circuit.id (model := .quantum AlgorithmGate.model oracles operations services) ctx)
    (fun _ => UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)
    (fun _ => ()) := by
  intro environment reference history _ state
  have identityTensor : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
      (1 : UnitaryOperator reference) = 1 := by
    apply Subtype.ext
    rw [unitaryOperator_prodTensor_identity]
    exact Matrix.one_kronecker_one
  have identityAction : (state.applyUnitary fun _ =>
      UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
        (1 : UnitaryOperator reference)) = state := by
    apply ExecutionState.ext
    intro entry
    simp only [ExecutionState.applyUnitary_block, identityTensor,
      DensityOperator.applyUnitary_one]
  simp only [UnitaryCircuit.identity_matrix, identityAction]
  exact (Circuit.execute_id_mapClassical (allowAllocation := false)
    (environment := environment) reference state).trans
      (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma readOnly_seq
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false)
    (firstChosen secondChosen : Store ctx →
      UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (firstRecord : Store ctx → first.Path) (secondRecord : Store ctx → second.Path)
    (firstActual : ReadOnly first firstChosen firstRecord)
    (secondActual : ReadOnly second secondChosen secondRecord) :
    ReadOnly (first.seq second) (fun store => (firstChosen store).seq (secondChosen store))
      (fun store => (firstRecord store, secondRecord store)) := by
  intro environment reference history _ state
  have actual := Circuit.execute_sequenceStoreUnitaryRecord first second
    (fun store => (store, firstRecord store)) (fun store => (store, secondRecord store))
    (fun store => (firstChosen store).matrix environment.quantum)
    (fun store => (secondChosen store).matrix environment.quantum)
    environment (firstActual environment) (secondActual environment) reference state
  simpa only [UnitaryCircuit.seq_matrix, Circuit.sequenceStoreRecord] using actual

/-- The proof-side selected native phase is read from the same actual retained output cell. -/
def phaseNative (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (index : Fin (width - 2))
    (store : Store ctx) : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  Instruction.placedPhaseProgram physical sameWires (layout.dirty index)
    (store.read (.storage (output index).toCStorageRef)).toFin

/-- The phase path records the actual finite read without modifying its original cell. -/
def phaseBitRecord (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (index : Fin (width - 2))
    (store : Store ctx) :
    (phaseBit (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires output index).Path :=
  let input := CInputRef.storage (output index).toCStorageRef
  Circuit.finiteSelectedPath (oracles := oracles) (allowAllocation := false)
    (operations := operations) (classicalOracles := services) input
    (Instruction.placedPhaseProgram physical sameWires (layout.dirty index))
    (store.read input).toFin

private lemma phaseBit_actual (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (index : Fin (width - 2)) :
    ReadOnly (oracles := oracles) (operations := operations) (services := services)
      (phaseBit layout physical sameWires output index)
      (phaseNative layout physical sameWires output index)
      (phaseBitRecord layout physical sameWires output index) := by
  intro environment reference history _ state
  exact (Circuit.finiteSelectedUnitary_execute (.storage (output index).toCStorageRef)
    (Instruction.placedPhaseProgram physical sameWires (layout.dirty index))
    environment state).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

/-- The actual phase sequence retains all finite reads in chronological order. -/
def phaseRangeRecord (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (count : Nat) → (indices : Fin count → Fin (width - 2)) → Store ctx →
      (Circuit.forRange count fun index => phaseBit (oracles := oracles)
        (operations := operations) (services := services) layout physical sameWires
          output (indices index)).Path
  | 0, _, _ => ()
  | count + 1, indices, store =>
      (phaseBitRecord layout physical sameWires output (indices 0) store,
        phaseRangeRecord layout physical sameWires output count
          (fun index => indices index.succ) store)

/-- A theorem-side native product for the actual finite reads; it is not runtime syntax input. -/
def phaseRangeNative (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (count : Nat) → (Fin count → Fin (width - 2)) → Store ctx →
      UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout
  | 0, _, _ => .identity AlgorithmGate.model oracles ctx.quantumLayout
  | count + 1, indices, store =>
      (phaseNative layout physical sameWires output (indices 0) store).seq
        (phaseRangeNative layout physical sameWires output count
          (fun index => indices index.succ) store)

private lemma phaseRange_actual (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    ∀ (count : Nat) (indices : Fin count → Fin (width - 2)),
    ReadOnly (oracles := oracles) (operations := operations) (services := services)
      (Circuit.forRange count fun index =>
        phaseBit layout physical sameWires output (indices index))
      (phaseRangeNative layout physical sameWires output count indices)
      (phaseRangeRecord layout physical sameWires output count indices) := by
  intro count
  induction count with
  | zero => intro indices; exact readOnly_id
  | succ count ih =>
      intro indices
      have actual := readOnly_seq _ _ _ _ _ _
        (phaseBit_actual (oracles := oracles) (operations := operations) (services := services)
          layout physical sameWires output (indices 0))
        (ih (fun index => indices index.succ))
      exact actual

/-- The actual native carry record is derived from its existing full execution/resource theorem. -/
def carryRecord (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) : Store ctx →
    (Carry.code (oracles := oracles) (operations := operations) (services := services)
      false false physical sameWires source layout.carryLayout (Nat.sub_le width 2)).Path :=
  Classical.choose (Carry.ordinary_record_resources (oracles := oracles)
    (operations := operations) (services := services) false physical sameWires source
      layout.carryLayout (Nat.sub_le width 2))

/-- This same derived record has the original low-source carry word, exact events and depth. -/
lemma carryRecord_actual (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    NativeRecordResources (oracles := oracles) (operations := operations) (services := services)
      physical sameWires
      (Carry.code false false physical sameWires source layout.carryLayout (Nat.sub_le width 2))
      (fun store => layout.carryLayout.gates ((storedWord source store).setWidth (width - 2)))
      (carryRecord layout physical sameWires source) :=
  Classical.choose_spec (Carry.ordinary_record_resources false physical sameWires source
    layout.carryLayout (Nat.sub_le width 2))

/-- Retain both real phase passes and the actual native carry selection beside the complements. -/
def record (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    (code (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source output).Path :=
  ((), (phaseRangeRecord layout physical sameWires output (width - 2) id store,
    (carryRecord layout physical sameWires source store,
      (phaseRangeRecord layout physical sameWires output (width - 2) id store, ()))))

/-- The theorem-side original native product reads the actual source and both real phase passes. -/
def selectedNative (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  (native physical sameWires layout.complementGates).seq
    ((phaseRangeNative layout physical sameWires output (width - 2) id store).seq
      ((native physical sameWires
        (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2)))).seq
        ((phaseRangeNative layout physical sameWires output (width - 2) id store).seq
          (native physical sameWires layout.complementGates))))

/-- Complete actual tail execution preserves every caller cell and all old joint-state labels. -/
lemma code_execute (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code layout physical sameWires source output).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((selectedNative layout physical sameWires source output entry.1).matrix
          environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          record layout physical sameWires source output entry.1)))) := by
  have complement := readOnly_fixed (operations := operations) (services := services)
    (native (oracles := oracles) physical sameWires layout.complementGates)
  have phase := phaseRange_actual (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires output (width - 2) id
  have carry : ReadOnly (oracles := oracles) (operations := operations) (services := services)
      (Carry.code false false physical sameWires source layout.carryLayout (Nat.sub_le width 2))
      (fun store => native physical sameWires
        (layout.carryLayout.gates ((storedWord source store).setWidth (width - 2))))
      (carryRecord layout physical sameWires source) :=
    (carryRecord_actual layout physical sameWires source).execution
  have suffix := readOnly_seq _ _ _ _ _ _ phase complement
  have restored := readOnly_seq _ _ _ _ _ _ carry suffix
  have phased := readOnly_seq _ _ _ _ _ _ phase restored
  have actual := readOnly_seq _ _ _ _ _ _ complement phased
  exact actual environment Reference state

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Tail
