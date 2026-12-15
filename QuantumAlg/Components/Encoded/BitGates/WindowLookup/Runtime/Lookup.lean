/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Model.BitWord.Placement
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete.Record
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Complete.Table
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split.Reference
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary.Split.Resources
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.QuantumTime

/-!
# Actual runtime table selection of the physical lookup template

Structural bit references read the existing classical array. Each selected row
supplies the original three native masked-X stages. The complete Store retains
its correlations with arbitrary quantum references.
-/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable

open Execution

noncomputable section

open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width wordWidth : Nat}

/-- Structural reads select each original row in the unchanged context. -/
def lookupCircuit (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat) :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  WholeLookup.code source frame target physical sameWires height

section

variable (source : CInputRef ctx (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)

local notation "loader" => lookupCircuit (oracles := oracles) (services := services)
  source frame target physical sameWires height

/-- The full syntactic path determines one complete table. -/
def lookupCircuit_table (path : (loader).Path) :
    Bool → Fin (2 ^ width) → Fin (2 ^ wordWidth) :=
  WholeLookup.pathTable source frame target physical sameWires height path

/-- The original lookup's actual Store and chronological path. -/
def lookupCircuit_record (store : Store ctx) : Store ctx × (loader).Path :=
  (store, (WholeLookup.record (oracles := oracles) (services := services)
    source frame target physical sameWires height store).2)

/-- The original table is recovered at every address from the actual returned lookup path. -/
lemma lookupCircuit_table_record (store : Store ctx) (top : Bool)
    (address : Fin (2 ^ width)) :
    lookupCircuit_table source frame target physical sameWires height
      (lookupCircuit_record (oracles := oracles) (services := services)
        source frame target physical sameWires height store).2 top address =
      tableValue (store.read source) top address :=
  WholeLookup.pathTable_record source frame target physical sameWires height store top address

end

/-- The real read, unchanged Store and exact selected physical matrix share the same record. -/
lemma lookupCircuit_execute (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (lookupCircuit source frame target physical sameWires height).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          (splitLookupProgram frame physical oracles target
            (tableValue (entry.1.read source)) height)).matrix environment.quantum)
          (1 : UnitaryOperator Reference)).mapClassical
        (fun entry =>
          let actual := lookupCircuit_record (oracles := oracles) (services := services)
            source frame target physical sameWires height entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  have native := WholeLookup.execute_original source frame target physical sameWires height
    environment Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at native
  refine native.trans (ExecutionState.executionState_mapClassical_congr _ ?_)
  funext entry
  simp only [lookupCircuit_record, WholeLookup.returned_store]
  rfl

/-- The actually selected native matrix gives dirty-target XOR on arbitrary coherent inputs. -/
lemma lookupBranch_coherent_reference (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth))) (store : Store ctx)
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width) (height : Nat) (covered : wordWidth ≤ 2 ^ height)
    (environment : oracles.Interpretation)
    {Reference : Register} {Index : Type} [Fintype Index] (state : Index → Data)
    (clean : ∀ label, frame.CleanFrom 0 (state label))
    (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    (splitLookupReferenceOperator frame physical oracles target
      (tableValue (store.read source)) height environment Reference).applyVec
      (∑ label, amplitude label •
        (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
          (physical.basisEquiv.symm (encoding.encode (state label)), reference label)).vec) =
      ∑ label, amplitude label •
        (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
          (physical.basisEquiv.symm (encoding.encode
            (splitLookupStep frame target (tableValue (store.read source)) (state label))),
              reference label)).vec :=
  splitLookup_coherent_reference frame physical oracles target
    (tableValue (store.read source)) height covered environment state clean reference amplitude

/-- Every actual branch retains exactly the selected template's native event pool. -/
lemma lookupCircuit_resourcePool (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)
    (path : (lookupCircuit (oracles := oracles) (services := services)
      source frame target physical sameWires height).Path) :
    (lookupCircuit source frame target physical sameWires height).resourcePool path =
      (splitLookupProgram frame physical oracles target
        (lookupCircuit_table source frame target physical sameWires height path) height).eventCost
          BitWord.model services := by
  unfold Circuit.resourcePool
  have trace := (WholeLookup.resources_original (oracles := oracles) (services := services)
    source frame target physical sameWires height path).1
  rw [show (lookupCircuit source frame target physical sameWires height).eventTrace path = _ from
    trace, UnitaryCircuit.ofList_eventTrace_eq_eventCost _ BitWord.model services]
  rfl

/-- Runtime table selection keeps the actual parallel masked-X CNOT ceiling. -/
lemma lookupCircuit_cnot_count_le (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)
    (covered : wordWidth ≤ 2 ^ height)
    (path : (lookupCircuit (oracles := oracles) (services := services)
      source frame target physical sameWires height).Path) :
    ResourcePool.count
      (model := .quantum AlgorithmGate.model oracles BitWord.model services) (.gate .cnot)
      ((lookupCircuit source frame target physical sameWires height).resourcePool path) ≤
        2 * (2 ^ width - 1) + 2 * 2 ^ width * (2 * wordWidth - 1) := by
  rw [lookupCircuit_resourcePool,
    UnitaryCircuit.unitaryCircuit_event_count_classical_context]
  exact splitLookupProgram_cnot_count_le frame physical oracles target
    (lookupCircuit_table source frame target physical sameWires height path) height covered

/-- No systems are added when the same native template is selected by an actual stored array. -/
lemma lookupCircuit_peakResidentSpace (source : CInputRef ctx
    (.fixedVector (2 ^ (width + 1)) (.unsignedWord wordWidth)))
    (frame : SelectorFrame encoding width) (target : LookupTarget frame wordWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat)
    (path : (lookupCircuit (oracles := oracles) (services := services)
      source frame target physical sameWires height).Path) :
    (lookupCircuit source frame target physical sameWires height).peakResidentSpace path =
      ctx.residentSpace := Circuit.fixed_peakResidentSpace _ _

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable
