/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input.WholeRow.Selected
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Selector.Match
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Observation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Unitary
import Lean.Elab.Tactic.Omega

/-! # The bare selector executes exactly the matrix selected by its original stored table -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (height : Nat) (top : Bool)

private abbrev rows (address : Fin (2 ^ addressWidth)) :=
  WholeRow.code (oracles := oracles) (services := services) source frame target
    physical sameWires top address height

private abbrev rowRecord (address : Fin (2 ^ addressWidth)) :=
  WholeRow.record (oracles := oracles) (services := services) source frame target
    physical sameWires top address height

private abbrev rowOperator (environment : oracles.Interpretation)
    (address : Fin (2 ^ addressWidth)) (store : Store ctx) : UnitaryOperator ctx.register :=
  (WholeRow.originalArm frame target physical sameWires height
    (tableValue (store.read source) top address)).matrix environment

private abbrev halfCode : Circuit
    (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  frame.circuit physical sameWires (rows source frame target physical sameWires height top)
    (SelectorTrie.prune addressWidth (fun _ => true))

private def halfRecord (store : Store ctx) :
    Store ctx × (halfCode (oracles := oracles) (services := services)
      source frame target physical sameWires height top).Path :=
  frame.circuitAtRecord physical sameWires
    (rows (oracles := oracles) (services := services) source frame target
      physical sameWires height top)
    (rowRecord source frame target physical sameWires height top)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) store

private def halfOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (enabledLookupProgram frame physical oracles target (tableValue (store.read source) top)
      (fun _ => true) height)).matrix environment

private lemma half_kept (store : Store ctx) :
    (halfRecord (oracles := oracles) (services := services)
      source frame target physical sameWires height top store).1 = store := by
  exact frame.circuitAtRecord_observe physical sameWires
    (rows source frame target physical sameWires height top)
    (rowRecord source frame target physical sameWires height top)
    id (fun address => WholeRow.returned_store source frame target physical sameWires top address
      height) (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) store

private abbrev halfNativeOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  frame.circuitAtOperator physical sameWires
    (rows (oracles := oracles) (services := services) source frame target
      physical sameWires height top)
    (rowRecord source frame target physical sameWires height top)
    (rowOperator source frame target physical sameWires height top environment)
    environment (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) store

private lemma half_native_matrix (environment : oracles.Interpretation) (store : Store ctx) :
    halfNativeOperator (services := services) source frame target physical sameWires height top
        environment store =
      halfOperator source frame target physical sameWires height top environment store :=
  frame.circuitAtOperator_eq_native physical sameWires
    (rows source frame target physical sameWires height top)
    (rowRecord source frame target physical sameWires height top)
    (rowOperator source frame target physical sameWires height top environment)
    (fun store => store.read source)
    (fun address store => congrArg (fun kept => kept.read source)
      (WholeRow.returned_store source frame target physical sameWires top address height store))
    (fun address input => WholeRow.nativeArm frame target physical height
      (tableValue input top address)) environment (fun _ _ => rfl)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) store

private lemma half_execute_native
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (halfCode source frame target physical sameWires height top)
      (halfRecord source frame target physical sameWires height top)
      (halfNativeOperator (services := services) source frame target physical sameWires height top
        environment.quantum) environment Reference state := by
  exact frame.circuitAt_execute physical sameWires
    (rows source frame target physical sameWires height top)
    (rowRecord source frame target physical sameWires height top)
    (rowOperator source frame target physical sameWires height top environment.quantum)
    environment
    (fun address => WholeRow.execute_original source frame target physical sameWires
      top address height environment)
    (SelectorTrie.prune addressWidth (fun _ => true)) 0 (by omega) 0 (by omega) Reference state

private lemma half_execute
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (halfCode source frame target physical sameWires height top)
      (halfRecord source frame target physical sameWires height top)
      (halfOperator source frame target physical sameWires height top environment.quantum)
      environment Reference state := by
  have same := funext (half_native_matrix (services := services)
    source frame target physical sameWires height top environment.quantum)
  rw [← same]
  exact half_execute_native source frame target physical sameWires height top
    environment Reference state


end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WholeLookup
