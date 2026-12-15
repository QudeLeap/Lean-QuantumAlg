/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Paid
public import QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Components.Gates.ClassicalMask.Paid
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget
import all QuantumAlg.Components.Gates.ClassicalMask.Input.Copy.Allocated
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Unitary
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex
import all QuantumAlg.Core.Base.Control.Operator
import Mathlib.Data.List.FinRange

/-!
# Complete native-mask semantics of allocated copies and correction

The operator on the original full quantum bank is the native X mask selected
by every actual input bit. The copied cells are allocated, written and released
by the same circuit. Every caller store, hidden service state, history and
external reference is retained, together with the entire actual execution
path. The structural input references may select bits from differently sized
stored values. No normalization, separation or initialized-copy premise is
required from the caller.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution ClassicalWorkspace

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private lemma operator_eq_cast_of_reindex {original extended : Register}
    (same : original = extended) (actual : UnitaryOperator extended)
    (expected : UnitaryOperator original)
    (agrees : UnitaryOperator.reindex
      (Equiv.cast (congrArg Register.Index same)).symm actual = expected) :
    actual = cast (congrArg UnitaryOperator same) expected := by
  cases same
  apply Subtype.ext
  exact congrArg Subtype.val agrees

private lemma nativeMaskOperator_underPrefix {outer inner : RuntimeCtx .quantum}
    {width : Nat} (target : OwnedTarget outer width) (extension : WorkspacePrefix outer inner)
    (same : outer.quantumWires = inner.quantumWires) {oracles : OracleModel}
    (environment : oracles.Interpretation) (mask : Fin width → Bool) :
    (target.underPrefix extension).nativeMaskOperator environment mask =
      cast (congrArg UnitaryOperator (register_eq_of_quantumWires same))
        (target.nativeMaskOperator environment mask) := by
  let basis := (Equiv.cast (congrArg Register.Index (register_eq_of_quantumWires same))).symm
  let originalOperation (index : Fin width) : UnitaryOperator outer.register :=
    if mask index then
      (Gate.singleQubitAt outer.quantumLayout oracles Gate.XOp (target.contextPosition index)
        (target.ownedTarget_contextPosition_qubit index)).matrix environment
    else 1
  let extendedOperation (index : Fin width) : UnitaryOperator inner.register :=
    if mask index then
      (Gate.singleQubitAt inner.quantumLayout oracles Gate.XOp
        ((target.underPrefix extension).contextPosition index)
        ((target.underPrefix extension).ownedTarget_contextPosition_qubit index)).matrix environment
    else 1
  have each (index : Fin width) :
      UnitaryOperator.reindex basis (extendedOperation index) = originalOperation index := by
    dsimp only [extendedOperation, originalOperation]
    split_ifs
    · have wireSame : outer.quantumLayout.wire (target.contextPosition index) =
          inner.quantumLayout.wire ((target.underPrefix extension).contextPosition index) :=
        (target.ownedTarget_contextPosition_wire index).trans
          ((target.underPrefix extension).ownedTarget_contextPosition_wire index).symm
      exact wireList_native_matrix outer.quantumWires inner.quantumWires
        outer.identitiesNodup inner.identitiesNodup same (target.contextPosition index)
        ((target.underPrefix extension).contextPosition index) wireSame
        (target.ownedTarget_contextPosition_qubit index)
        ((target.underPrefix extension).ownedTarget_contextPosition_qubit index) environment
    · exact UnitaryOperator.unitaryOperator_reindex_one basis
  have every (indices : List (Fin width)) :
      UnitaryOperator.reindex basis
          ((indices.map extendedOperation).foldr (fun operation tail => tail * operation) 1) =
        (indices.map originalOperation).foldr (fun operation tail => tail * operation) 1 := by
    induction indices with
    | nil => exact UnitaryOperator.unitaryOperator_reindex_one basis
    | cons index indices ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [UnitaryOperator.unitaryOperator_reindex_mul, ih, each]
  have mapped : UnitaryOperator.reindex basis
        ((target.underPrefix extension).nativeMaskOperator environment mask) =
      target.nativeMaskOperator environment mask := by
    simpa only [OwnedTarget.nativeMaskOperator, List.ofFn_eq_map,
      extendedOperation, originalOperation] using every (List.finRange width)
  exact operator_eq_cast_of_reindex (register_eq_of_quantumWires same) _ _ mapped

open scoped Classical in
/-- The actual copied-bit circuit applies the original-input native mask, preserving every caller
value, service state, prior history, reference correlation and complete execution path. -/
public lemma paidCode_execute {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (inputs : Fin width → CInputRef ctx .bit)
    (oracles : OracleModel) (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    ∃ path : Store ctx → (paidCode target inputs oracles services).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (paidCode target inputs oracles services).execute environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (target.nativeMaskOperator environment.quantum
              (fun index => (entry.1.read (inputs index)).toBool))
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              (entry.1, (entry.2.1, (entry.2.2, path entry.1))) := by
  let originalOperator (store : Store ctx) := target.nativeMaskOperator environment.quantum
    (fun index => (store.read (inputs index)).toBool)
  obtain ⟨record, actualOperator, equation, preserves, agrees⟩ :=
    withCellsWithQuantumWiresFrom_hasExactUnitaryRecord environment originalOperator
      (Transport.id ctx) rfl (copyShapes width)
      (fun cells distinct transport _ _ extension =>
        paidBody (target.underPrefix extension) cells distinct
          (fun index => transport.liftInput (inputs index)) oracles services)
      (by
        intro inner cells distinct transport separated innerSame extension
        let copies := copyInputsStep AlgorithmGate.model oracles services
          (fun index => transport.liftInput (inputs index)) (workspaceBit cells)
        refine ⟨(fun store =>
          let copied := copies store
          (copied.1, (copied.2, allocatedSelectedPath (target.underPrefix extension)
            cells distinct oracles BitWord.model services copied.1))),
          (fun store => allocatedSelectedOperator (target.underPrefix extension)
            cells distinct environment.quantum (copies store).1), ?_, ?_, ?_⟩
        · intro reference history _ state
          exact (paidBody_execute (target.underPrefix extension) cells distinct
            (fun index => transport.liftInput (inputs index)) oracles services
            environment reference state).trans
              (ExecutionState.executionState_mapClassical_congr _ rfl)
        · intro caller store reads
          exact (allocatedMaskCopies_readsAs AlgorithmGate.model oracles services
            inputs cells distinct transport separated caller store reads).2
        · intro caller store reads
          have copied := (allocatedMaskCopies_readsAs AlgorithmGate.model oracles services
            inputs cells distinct transport separated caller store reads).1
          have sameMask :
              (fun index => ((copies store).1.read
                (.storage (workspaceBit cells index).toCStorageRef)).toBool) =
              (fun index => (caller.read (inputs index)).toBool) := by
            funext index
            exact congrArg (fun value => value.toBool) (copied index)
          have selected := allocatedSelectedOperator_eq_nativeMaskOperator
            (target.underPrefix extension) cells distinct environment.quantum (copies store).1
          have native := congrArg
            ((target.underPrefix extension).nativeMaskOperator environment.quantum) sameMask
          exact selected.trans (native.trans
            (nativeMaskOperator_underPrefix target extension innerSame environment.quantum _)))
  have operators : actualOperator = originalOperator := by
    funext store
    exact agrees store store (Transport.workspaceTransport_readsAs_id store)
  refine ⟨fun store => (record store).2, ?_⟩
  intro Reference History _ state
  change (withCellsWithQuantumWiresFrom
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (copyShapes width)
    (fun cells distinct transport _ _ extension =>
      paidBody (target.underPrefix extension) cells distinct
        (fun index => transport.liftInput (inputs index)) oracles services)).execute
      environment Reference state = _
  rw [equation, operators]
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  have restored : (record entry.1).1 = entry.1 :=
    Transport.workspaceTransport_readsAs_id_iff.mp
      (preserves entry.1 entry.1 (Transport.workspaceTransport_readsAs_id entry.1))
  exact congrArg (fun store : Store ctx =>
    (store, (entry.2.1, (entry.2.2, (record entry.1).2)))) restored

end

end QuantumAlg.Gate.ClassicalMask
