/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Scope
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.OriginalOperator
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Unitary
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # Complete original lookup semantics through the real lexical scratch bank -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma placedOfWires_eq_cast {gates : GateModel} {oracles : OracleModel} {count : Nat}
    (physical : QuantumLayout count) (program : UnitaryCircuit gates oracles physical)
    (environment : oracles.Interpretation) {outer inner : List QuantumWire}
    (outerDistinct : (outer.map QuantumWire.identity).Nodup)
    (innerDistinct : (inner.map QuantumWire.identity).Nodup) (same : outer = inner)
    (outerWires : physical.wires = (QuantumLayout.ofWires outer outerDistinct).wires)
    (innerWires : physical.wires = (QuantumLayout.ofWires inner innerDistinct).wires)
    (registerEq : (QuantumLayout.ofWires outer outerDistinct).register =
      (QuantumLayout.ofWires inner innerDistinct).register) :
    (unitaryOfEqualWires physical _ innerWires program).matrix environment =
      cast (congrArg UnitaryOperator registerEq)
        ((unitaryOfEqualWires physical _ outerWires program).matrix environment) := by
  subst inner
  rfl

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (onto : Function.Surjective encoding.encode)
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (height : Nat) (covered : wordWidth ≤ 2 ^ height)
  (matching : ∀ index, (placement.layout.wire (placement.position index)).identity =
    (physical.toQuantum.wire (target.word.bit index).wire).identity)

private def originalOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (splitLookupProgram frame physical oracles target (tableValue (store.read source))
      height)).matrix environment

include onto covered matching in
/-- The actual fixed load restores every old cell and keeps the full reference and true path. -/
lemma scopedCode_execute
    (environment : (Model (oracles := oracles) (services := services)).Environment) :
    ∃ path : Store ctx → (scopedCode (services := services) source frame target physical
        sameWires placement height).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (scopedCode (services := services) source frame target physical sameWires placement
          height).execute environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (originalOperator source frame target physical sameWires height
              environment.quantum entry.1) (1 : UnitaryOperator Reference)).mapClassical
            fun entry => (entry.1, (entry.2.1, (entry.2.2, path entry.1))) := by
  let expected := originalOperator source frame target physical sameWires height environment.quantum
  obtain ⟨actualRecord, actualOperator, equation, preserves, agrees⟩ :=
    withCellsWithQuantumWiresFrom_hasExactUnitaryRecord environment expected
      (Transport.id ctx) rfl (Gate.ClassicalMask.copyShapes wordWidth)
      (scopedBody source frame target physical sameWires placement height)
      (by
        intro inner cells distinct lift separated same extension
        let lifted := lift.liftInput source
        let wires := sameWires.trans (quantumLayout_wires_of_quantumWires same)
        let placed := placement.underPrefix extension
        have disjoint {shape : CShape} (input : CInputRef ctx shape) (index : Fin wordWidth) :
            (Gate.ClassicalMask.workspaceBit cells index).key ∉
              (lift.liftInput input).storageKeys :=
          Cells.workspaceCells_transportSeparated_avoids_of_mem cells lift separated
            (workspaceCells_refAt_key_mem_keys (fun _ : Fin wordWidth => CShape.bit) cells index)
            input
        refine ⟨record (oracles := oracles) (services := services)
            lifted frame target physical wires placed cells distinct height,
          operator (services := services) lifted frame target physical wires placed cells distinct
            height environment.quantum, ?_, ?_, ?_⟩
        · intro Reference History _ state
          unfold scopedBody
          rw [Circuit.execute_identity_embed]
          exact execute_record lifted frame target physical wires placed cells distinct
            height environment Reference state
        · intro caller store reads shape observed
          exact (record_observe (oracles := oracles) (services := services)
            lifted frame target physical wires placed cells distinct height
              (lift.liftInput observed)
            (disjoint observed) store).trans (reads observed)
        · intro caller store reads
          rw [operator_eq_original onto lifted frame target physical wires placed cells distinct
            height covered matching (disjoint source), reads source]
          exact placedOfWires_eq_cast physical.toQuantum
            (splitLookupProgram frame physical oracles target (tableValue (caller.read source))
              height) environment.quantum ctx.identitiesNodup inner.identitiesNodup
            same sameWires wires (register_eq_of_quantumWires same))
  have operators : actualOperator = expected := by
    funext store
    exact agrees store store (Transport.workspaceTransport_readsAs_id store)
  refine ⟨fun store => (actualRecord store).2, ?_⟩
  intro Reference History _ state
  unfold scopedCode withCellsWithQuantumWires
  rw [equation, operators]
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  have restored : (actualRecord entry.1).1 = entry.1 :=
    Transport.workspaceTransport_readsAs_id_iff.mp
      (preserves entry.1 entry.1 (Transport.workspaceTransport_readsAs_id entry.1))
  exact congrArg (fun store : Store ctx =>
    (store, (entry.2.1, (entry.2.2, (actualRecord entry.1).2)))) restored

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
