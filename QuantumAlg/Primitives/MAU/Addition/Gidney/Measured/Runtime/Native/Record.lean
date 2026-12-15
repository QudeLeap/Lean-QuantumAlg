/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Offset.Execution

/-!
# Exact full-state records of runtime-selected native words

These equations concern the existing execution and its actual selected path.
They retain every classical cell, the persistent hidden state, chronological
history, subnormalized input block and arbitrary external reference system.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- An exact equation of an existing native-word circuit and its complete actual record. -/
def NativeRecord (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (code : Circuit (.quantum AlgorithmGate.model oracles operations services) ctx ctx false)
    (word : Store ctx → List (GateSpec encoding)) (record : Store ctx → code.Path) : Prop :=
  ∀ (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
    services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    code.execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native physical sameWires (word entry.1)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, record entry.1))))

/-- The actual empty instruction has its unique path and identity on the full joint state. -/
lemma nativeRecord_id (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    NativeRecord (oracles := oracles) (operations := operations) (services := services)
      physical sameWires
      (Circuit.id (model := .quantum AlgorithmGate.model oracles operations services)
        (allowAllocation := false) ctx) (fun _ => []) (fun _ => ()) := by
  intro environment reference history _ initial
  have identityTensor : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
      (1 : UnitaryOperator reference) = 1 := by
    apply Subtype.ext
    rw [unitaryOperator_prodTensor_identity]
    exact Matrix.one_kronecker_one
  have identityAction : (initial.applyUnitary fun _ =>
      UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
        (1 : UnitaryOperator reference)) = initial := by
    apply ExecutionState.ext
    intro entry
    simp only [ExecutionState.applyUnitary_block, identityTensor,
      DensityOperator.applyUnitary_one]
  simp only [native_nil_matrix, identityAction]
  exact (Circuit.execute_id_mapClassical (allowAllocation := false)
    (environment := environment) reference initial).trans
      (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

/-- Reading one existing source bit records the real fixed arm and its complete native matrix. -/
lemma nativeRecord_bit {width : Nat} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (GateSpec encoding)) :
    NativeRecord (oracles := oracles) (operations := operations) (services := services)
      physical sameWires (bitChoice physical sameWires source index whenTrue whenFalse)
      (fun store => if (storedWord source store).getLsbD index.val then whenTrue else whenFalse)
      (fun store => (bitRecord physical sameWires source index whenTrue whenFalse store).2) := by
  intro environment reference history _ initial
  exact bitChoice_execute physical sameWires source index whenTrue whenFalse
    environment reference initial

/-- Exact native equations compose on the same actual Store and retain both chronological paths. -/
lemma nativeRecord_seq (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : Circuit (.quantum AlgorithmGate.model oracles operations services)
      ctx ctx false) (firstWord secondWord : Store ctx → List (GateSpec encoding))
    (firstRecord : Store ctx → first.Path) (secondRecord : Store ctx → second.Path)
    (firstEquation : NativeRecord physical sameWires first firstWord firstRecord)
    (secondEquation : NativeRecord physical sameWires second secondWord secondRecord) :
    NativeRecord physical sameWires (first.seq second)
      (fun store => firstWord store ++ secondWord store)
      (fun store => (firstRecord store, secondRecord store)) := by
  intro environment reference history _ initial
  have composed := Circuit.execute_sequenceStoreUnitaryRecord first second
    (fun store => (store, firstRecord store)) (fun store => (store, secondRecord store))
    (fun store => (native physical sameWires (firstWord store)).matrix environment.quantum)
    (fun store => (native physical sameWires (secondWord store)).matrix environment.quantum)
    environment (firstEquation environment) (secondEquation environment) reference initial
  simpa only [native_append_matrix, Circuit.sequenceStoreRecord] using composed

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
