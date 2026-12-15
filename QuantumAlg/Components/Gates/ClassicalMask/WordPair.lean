/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.ClassicalMask.Input
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction

import all QuantumAlg.Components.Gates.ClassicalMask.Bank.Placement
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Semantics
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.NativeMask
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Semantics
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Events
import all QuantumAlg.Components.Gates.ClassicalMask.Paid.Resources
import Batteries.Data.BitVec.Lemmas

/-!
# Paid loading of two stored words in a complete physical encoding

Two original structural operands supply their bits directly to the existing
paid parallel mask. The actual target word is placed inside one owned entry
of the complete caller bank. Coordinate values only interpret the resulting
operator; no stored value constructs circuit syntax. Other quantum systems,
references, hidden service state and full execution histories remain present.
-/

namespace QuantumAlg.Gate.ClassicalMask.WordPair

open Execution Gate.ClassicalMask EncodedBit.WindowLookup

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Two structural sources are read directly, without constructing a packed classical word. -/
def inputs (x y : CInputRef ctx (.unsignedWord width)) :
    Fin (width + width) → CInputRef ctx .bit :=
  Fin.append (unsignedWordInputs x) (unsignedWordInputs y)

/-- The actual word value is used only to interpret the selected quantum operator. -/
def value (source : CInputRef ctx (.unsignedWord width)) (store : Store ctx) :
    Fin (2 ^ width) :=
  EncodedBit.StoredWordInput.storedWord source store

/-- Numerical concatenation is proof data for the two source words, never an input operand. -/
def constant (x y : Fin (2 ^ width)) : Fin (2 ^ (width + width)) :=
  (BitVec.ofFin y ++ BitVec.ofFin x).toFin

lemma constant_bit_left (x y : Fin (2 ^ width)) (index : Fin width) :
    (constant x y).val.testBit (index.castAdd width).val = x.val.testBit index.val := by
  change (BitVec.ofFin y ++ BitVec.ofFin x).getLsbD index.val = _
  rw [BitVec.getLsbD_append, ite_eq_left index.isLt, BitVec.getLsbD_ofFin]

lemma constant_bit_right (x y : Fin (2 ^ width)) (index : Fin width) :
    (constant x y).val.testBit (index.natAdd width).val = y.val.testBit index.val := by
  change (BitVec.ofFin y ++ BitVec.ofFin x).getLsbD (width + index.val) = _
  rw [BitVec.getLsbD_append, ite_eq_right (by omega : ¬width + index.val < width)]
  simp only [Nat.add_sub_cancel_left, BitVec.getLsbD_ofFin]

lemma inputs_read (x y : CInputRef ctx (.unsignedWord width)) (store : Store ctx)
    (index : Fin (width + width)) :
    (store.read (inputs x y index)).toBool =
      (constant (value x store) (value y store)).val.testBit index.val := by
  refine Fin.addCases (fun position => ?_) (fun position => ?_) index
  · rw [constant_bit_left]
    simpa only [inputs, Fin.append_left, unsignedWordInputs, value,
      EncodedBit.StoredWordInput.storedWord] using
      EncodedBit.StoredWordInput.input_lsb x store position
  · rw [constant_bit_right]
    simpa only [inputs, Fin.append_right, unsignedWordInputs, value,
      EncodedBit.StoredWordInput.storedWord] using
      EncodedBit.StoredWordInput.input_lsb y store position

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  (bank : OwnedBank ctx) (physical : QubitLayout encoding.width)
  (word : EncodedBit.Word encoding (width + width))
  (positions : Fin (width + width) ↪ Fin bank.count)
  (placement : ∀ index, physical.toQuantum.wire (word.bit index).wire =
    bank.layout.wire (positions index))

/-- The selected X/Y positions belong to this actual existing quantum entry. -/
def target : OwnedTarget ctx (width + width) :=
  bank.placedWordTarget physical word positions placement

/-- Fixed paid copies and fixed binary X/identity arms load both runtime coordinates. -/
def code (x y : CInputRef ctx (.unsignedWord width)) (services : ClassicalOracleModel) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  paidCode (target bank physical word positions placement) (inputs x y) .empty services

variable (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (distinct : Function.Injective fun index => (word.bit index).wire)

/-- The same full native word interprets each returned input Store, including every high bit. -/
def operator (x y : CInputRef ctx (.unsignedWord width)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordXProgram physical .empty word distinct
      (constant (value x store) (value y store)))).matrix environment

lemma nativeMask_eq (x y : CInputRef ctx (.unsignedWord width)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) :
    (target bank physical word positions placement).nativeMaskOperator environment
        (fun index => (store.read (inputs x y index)).toBool) =
      operator physical word sameWires distinct x y store environment := by
  have physicalWord := wordXProgram_nativeMaskOperator physical sameWires word
    distinct (target bank physical word positions placement)
    (bank.placedWordTarget_sameTargets physical word positions placement)
    .empty environment (constant (value x store) (value y store))
  exact (congrArg ((target bank physical word positions placement).nativeMaskOperator environment)
    (funext (inputs_read x y store))).trans physicalWord.symm

/-- Paid loading preserves the full caller Store and the actual complete correlated history. -/
lemma code_execute (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment) :
    ∃ path : Store ctx → (code bank physical word positions placement x y services).Path,
      ∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (services.HiddenState × History)),
        (code bank physical word positions placement x y services).execute
          environment Reference state =
          (state.applyUnitary fun entry => UnitaryOperator.prodTensor
            (operator physical word sameWires distinct x y entry.1 environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical fun entry =>
              (entry.1, (entry.2.1, (entry.2.2, path entry.1))) := by
  obtain ⟨path, actual⟩ := paidCode_execute (target bank physical word positions placement)
    (inputs x y) .empty services environment
  refine ⟨path, ?_⟩
  intro Reference History _ state
  have execution := actual Reference state
  simp only [nativeMask_eq bank physical word positions placement sameWires distinct] at execution
  exact execution

lemma code_resourcePool (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (path : (code bank physical word positions placement x y services).Path) :
    ∃ selected ≤ width + width,
      (code bank physical word positions placement x y services).resourcePool path =
        (width + width) • ResourcePool.singleton
          (model := .quantum AlgorithmGate.model .empty BitWord.model services)
          (.classicalOperation (.bit .copy)) +
          selected • ResourcePool.singleton
            (model := .quantum AlgorithmGate.model .empty BitWord.model services)
            (.gate .singleQubit) :=
  paidCode_resourcePool (target bank physical word positions placement) (inputs x y)
    .empty services path

lemma code_quantumTime_le (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (path : (code bank physical word positions placement x y services).Path) :
    (code bank physical word positions placement x y services).quantumTime path ≤ 1 :=
  paidCode_quantumTime_le (target bank physical word positions placement) (inputs x y)
    .empty services path

lemma code_classicalDepth (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (path : (code bank physical word positions placement x y services).Path) :
    (code bank physical word positions placement x y services).depth
      Resource.Event.classicalOperationWeight path = width + width :=
  paidCode_classicalDepth (target bank physical word positions placement) (inputs x y)
    .empty services path

lemma code_peakResidentSpace_le (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (path : (code bank physical word positions placement x y services).Path) :
    (code bank physical word positions placement x y services).peakResidentSpace path ≤
      ((copyShapes (width + width)).map (SpacePool.ofShape (kind := .quantum))).sum +
        ctx.residentSpace :=
  paidCode_peakResidentSpace_le (target bank physical word positions placement) (inputs x y)
    .empty services path

lemma code_peakAuxiliarySpace_le (x y : CInputRef ctx (.unsignedWord width))
    (services : ClassicalOracleModel)
    (path : (code bank physical word positions placement x y services).Path) :
    (code bank physical word positions placement x y services).peakAuxiliarySpace path ≤
      ((copyShapes (width + width)).map (SpacePool.ofShape (kind := .quantum))).sum +
        ctx.auxiliarySpace :=
  paidCode_peakAuxiliarySpace_le (target bank physical word positions placement) (inputs x y)
    .empty services path

end

end QuantumAlg.Gate.ClassicalMask.WordPair
