/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Controlled.Row
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Circuit.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Selector.Pruning
import Lean.Elab.Tactic.Omega

/-! # The real selector retains each fixed stored callback and its complete path -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth)
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
  (height : Nat) (top : Bool)

private def originalTrie (addressWidth : Nat) : SelectorTrie addressWidth :=
  SelectorTrie.prune addressWidth (fun _ => true)

private def leafRecord (address : Fin (2 ^ addressWidth)) (store : Store ctx) :
    Store ctx × ((leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top) address).Path :=
  MaskControlled.fromRowRecord physical sameWires placement cells distinct
    (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
    (fun bit => Ne.symm (target.outsideStack bit _)) height
    (.vectorGet source (index top address)) store

private def leafOperator (environment : oracles.Interpretation)
    (address : Fin (2 ^ addressWidth)) (store : Store ctx) : UnitaryOperator ctx.register :=
  MaskControlled.fromRowOperator (services := services) physical sameWires placement cells distinct
    (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
    (fun bit => Ne.symm (target.outsideStack bit _)) height
    (.vectorGet source (index top address)) environment store

/-- The retained lower address record uses the actual row-copy Store at every executed leaf. -/
def halfRecord (store : Store ctx) :
    Store ctx × (half (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top).Path :=
  frame.circuitAtRecord physical sameWires (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    (leafRecord source frame target physical sameWires placement cells distinct height top)
    (originalTrie addressWidth) 0 (by omega) 0 (by omega) store

/-- The selector folds the original order of each real controlled row operator. -/
def halfOperator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  frame.circuitAtOperator physical sameWires (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    (leafRecord source frame target physical sameWires placement cells distinct height top)
    (leafOperator (services := services)
      source frame target physical sameWires placement cells distinct height top environment)
    environment (originalTrie addressWidth) 0 (by omega) 0 (by omega) store

private lemma leaf_execute (address : Fin (2 ^ addressWidth))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (leaf source frame target physical sameWires placement cells distinct height top address)
      (leafRecord source frame target physical sameWires placement cells distinct height top
        address)
      (leafOperator (services := services) source frame target physical sameWires placement cells
        distinct height top environment.quantum address) environment Reference state :=
  MaskControlled.fromRow_execute physical sameWires placement cells distinct
    (frame.stack ⟨addressWidth, by omega⟩) target.word.bit
    (fun bit => Ne.symm (target.outsideStack bit _)) height
    (.vectorGet source (index top address)) environment Reference state

/-- Every retained callback acts on the original complete Store, history and Reference. -/
lemma half_execute
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (half source frame target physical sameWires placement cells distinct height top)
      (halfRecord source frame target physical sameWires placement cells distinct height top)
      (halfOperator (services := services) source frame target physical sameWires placement cells
        distinct height top environment.quantum) environment Reference state := by
  exact frame.circuitAt_execute physical sameWires (leaf (oracles := oracles) (services := services)
      source frame target physical sameWires placement cells distinct height top)
    (leafRecord source frame target physical sameWires placement cells distinct height top)
    (leafOperator (services := services)
      source frame target physical sameWires placement cells distinct height top
        environment.quantum)
    environment
    (fun address => leaf_execute source frame target physical sameWires placement cells distinct
      height top address environment)
    (originalTrie addressWidth) 0 (by omega) 0 (by omega) Reference state


end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
