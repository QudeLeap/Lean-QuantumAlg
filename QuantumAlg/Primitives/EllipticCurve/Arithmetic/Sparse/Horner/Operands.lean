/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Controlled.Program

/-! # Original quantum multiplier ports beside the parameterized selected arithmetic frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

abbrev OperandRegisters (params : Parameters) (Saved : Type) :=
  Controlled.SelectedRegisters params × Saved

abbrev operandEncoding (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved) :
    BinaryLabelEncoding (OperandRegisters params Saved) :=
  BinaryLabelEncoding.prod (Controlled.selectorEncoding params) saved

/-- Static original-port choice; no quantum word is copied or measured for circuit selection. -/
inductive MultiplierPort (params : Parameters) {Saved : Type}
    (saved : BinaryLabelEncoding Saved) where
  | addend (index : Fin (width params))
  | retained (bit : EncodedBit saved)

variable (params : Parameters) {Saved : Type} (saved : BinaryLabelEncoding Saved)

def operandSourceBit (index : Fin (width params)) : EncodedBit (operandEncoding params saved) :=
  BinaryLabelEncoding.prodLeftBit (Controlled.selectorEncoding params) saved
    (BinaryLabelEncoding.prodLeftBit (encoding params)
      (BinaryLabelEncoding.prod BinaryLabelEncoding.bool BinaryLabelEncoding.bool)
      (addendBit params index))

def operandLatchBit : EncodedBit (operandEncoding params saved) :=
  BinaryLabelEncoding.prodLeftBit (Controlled.selectorEncoding params) saved
    (Controlled.selectorBit params)

def operandSavedBit (bit : EncodedBit saved) : EncodedBit (operandEncoding params saved) :=
  BinaryLabelEncoding.prodRightBit (Controlled.selectorEncoding params) saved bit

def operandMultiplierBit : MultiplierPort params saved → EncodedBit (operandEncoding params saved)
  | .addend index => operandSourceBit params saved index
  | .retained bit => operandSavedBit params saved bit

lemma operandSourceBit_get (index : Fin (width params)) (state : OperandRegisters params Saved) :
    (operandSourceBit params saved index).get state = state.1.1.1.1.val.testBit index.val := by
  change (MAU.Addition.TTK.leftBit (width params) index).get state.1.1.1 = _
  exact MAU.Addition.TTK.ttkLeftBit_get (width params) index state.1.1.1

lemma operandLatchBit_get (state : OperandRegisters params Saved) :
    (operandLatchBit params saved).get state = state.1.2.1 := rfl

/-- The same clean-work selected-add native instructions act only on the original prefix. -/
def operandAdditionGates : List (GateSpec (operandEncoding params saved)) :=
  (Controlled.controlledAdditionGates params).map (GateSpec.prodLeft saved)

def operandAdditionProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (operandEncoding params saved).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (operandAdditionGates params saved)

lemma operandAdditionGates_step (state : OperandRegisters params Saved) :
    stepList (operandAdditionGates params saved) state =
      (Controlled.controlledAdditionStep params state.1, state.2) := by
  rw [operandAdditionGates, stepList_prodLeft]
  rfl

lemma operandAddition_clean_canonical (source target : Word params)
    (sourceCanonical : Canonical params source) (targetCanonical : Canonical params target)
    (selected : Bool) (retained : Saved) :
    stepList (operandAdditionGates params saved)
        ((((source, target), false), (selected, false)), retained) =
      ((((source, if selected then modularSumWord params source target else target), false),
        (selected, false)), retained) := by
  rw [operandAdditionGates_step, Controlled.controlledAddition_clean_canonical
    params source target sourceCanonical targetCanonical]
  rfl

lemma operandMultiplier_retained (port : MultiplierPort params saved) (source target : Word params)
    (sourceCanonical : Canonical params source) (targetCanonical : Canonical params target)
    (selected : Bool) (retained : Saved) :
    (operandMultiplierBit params saved port).get
        (stepList (operandAdditionGates params saved)
          ((((source, target), false), (selected, false)), retained)) =
      (operandMultiplierBit params saved port).get
        ((((source, target), false), (selected, false)), retained) := by
  rw [operandAddition_clean_canonical params saved source target sourceCanonical targetCanonical]
  cases port with
  | addend index =>
      exact (operandSourceBit_get params saved index _).trans
        (operandSourceBit_get params saved index _).symm
  | retained bit => rfl

lemma operandAddition_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (operandEncoding params saved) (operandAdditionProgram params saved)
      environment (fun state => (Controlled.controlledAdditionStep params state.1, state.2)) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (operandAdditionGates params saved)
    (operandAdditionGates_step params saved) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Horner
