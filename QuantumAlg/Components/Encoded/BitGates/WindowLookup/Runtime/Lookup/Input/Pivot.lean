/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Lookup.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Classical.Cost
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Local.Size
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.SelectedOperators
import all QuantumAlg.Components.Gates.ClassicalMask.Input
import Lean.Elab.Tactic.Omega

/-! # The original physical lookup pivot reads its original table row directly -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.StructuralPivot

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)

private abbrev Model :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Reuse the original lookup leaf's actual last selector bit. -/
private def control : EncodedBit encoding :=
  frame.stack ⟨addressWidth, by omega⟩

private lemma control_outside (bit : Fin wordWidth) :
    (control frame).wire ≠ (target.word.bit bit).wire :=
  Ne.symm (target.outsideStack bit _)

/-- Every flag reads its original full-address row without a copy cell. -/
private def flags (top : Bool) (address : Fin (2 ^ addressWidth)) :
    Fin wordWidth → CInputRef ctx .bit :=
  Gate.ClassicalMask.unsignedWordInputs (.vectorGet source (index top address))

/-- Execute the original center CNOT or the empty-mask identity on the actual wires. -/
def code (top : Bool) (address : Fin (2 ^ addressWidth)) :
    Circuit (Model (oracles := oracles) (services := services)) ctx ctx false :=
  MaskPivot.code physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false

/-- Retain the actual arm path selected by the original read. -/
def record (top : Bool) (address : Fin (2 ^ addressWidth)) (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      source frame target physical sameWires top address).Path :=
  MaskPivot.record physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false store

/-- The selected center is the original CNOT operator at the same physical positions. -/
def operator (top : Bool) (address : Fin (2 ^ addressWidth))
    (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskPivot.operator physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false environment store

lemma operator_eq_first (top : Bool) (address : Fin (2 ^ addressWidth))
    (environment : oracles.Interpretation) (store : Store ctx) :
    operator source frame target physical sameWires top address environment store =
      match MaskPair.firstPosition (flags source top address) store with
      | none => MaskPair.identityOperator (ctx := ctx) oracles environment
      | some bit =>
        (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
          ((GateSpec.cnot (control frame) (target.word.bit bit)
            (control_outside frame target bit)).program physical oracles)).matrix environment :=
  MaskPivot.operator_eq_first physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false environment store

lemma record_store (top : Bool) (address : Fin (2 ^ addressWidth)) (store : Store ctx) :
    (record (oracles := oracles) (services := services)
      source frame target physical sameWires top address store).1 = store := by
  unfold record MaskPivot.record
  exact MaskSelection.record_store _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl) _ store

lemma execute_record (top : Bool) (address : Fin (2 ^ addressWidth))
    (environment : (Model (oracles := oracles) (services := services)).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code source frame target physical sameWires top address)
      (record source frame target physical sameWires top address)
      (operator source frame target physical sameWires top address environment.quantum)
      environment Reference state :=
  MaskPivot.execute_record physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false environment Reference state

lemma quantumTime_le_one (top : Bool) (address : Fin (2 ^ addressWidth))
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires top address).Path) :
    (code source frame target physical sameWires top address).quantumTime path ≤ 1 :=
  MaskPivot.quantumTime_le physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false path

lemma classicalWeight_zero (top : Bool) (address : Fin (2 ^ addressWidth))
    (path : (code (oracles := oracles) (services := services)
      source frame target physical sameWires top address).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code source frame target physical sameWires top address).resourcePool path) = 0 :=
  MaskPivot.classicalCost_zero physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false path

lemma code_size (top : Bool) (address : Fin (2 ^ addressWidth)) :
    (code (oracles := oracles) (services := services)
      source frame target physical sameWires top address).size = 2 + wordWidth * 4 :=
  MaskPivot.code_size physical sameWires (control frame) target.word.bit
    (control_outside frame target) (flags source top address) false

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.StructuralPivot
