/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Multiplier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Horner.Arithmetic
import all QuantumAlg.Components.Encoded.BitGates.Word.CopyValue

/-!
# Paid square (multiplier params) copy into an existing original clean word

The original source is XORed into the original retained (multiplier params) word.
The accumulator, every flag and the entire remaining caller frame are kept
exactly. No word is allocated. The two copy directions each pay the original public-(width
    params) CNOT count.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square

noncomputable section

open QuantumAlg.EncodedBit GateSpec Horner

variable (params : Parameters) {Rest : Type} (rest : BinaryLabelEncoding Rest)

abbrev savedEncoding : BinaryLabelEncoding ((Word params) × Rest) :=
  BinaryLabelEncoding.prod (BinaryLabelEncoding.finIdentity (width params)) rest

def multiplier : (RetainedMultiplier params) ((savedEncoding params) rest) where
  value := Prod.fst
  bits := fun index => BinaryLabelEncoding.prodLeftBit (BinaryLabelEncoding.finIdentity (width
      params))
    rest (BinaryLabelEncoding.finIdentityBit (width params) (WireAddress.littleEndianWire index))
  reads := by
    intro retained index
    change retained.1.val.testBit
      (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
    rw [WireAddress.bitIndex_littleEndianWire]

def outerBit (outer : EncodedBit rest) : EncodedBit ((savedEncoding params) rest) :=
  BinaryLabelEncoding.prodRightBit (BinaryLabelEncoding.finIdentity (width params)) rest outer

lemma outer_multiplier_ne (outer : EncodedBit rest) (index : Fin (width params)) :
    ((operandSavedBit params) ((savedEncoding params) rest) ((outerBit params) rest outer)).wire ≠
      ((operandMultiplierBit params) ((savedEncoding params) rest)
        (.retained (((multiplier params) rest).bits index))).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (ModularAddition.Controlled.selectorEncoding params).width + ((width params) +
      outer.wire.val) = (ModularAddition.Controlled.selectorEncoding params).width + ((width
      params) - 1 - index.val) at positions
  have bounded := index.isLt
  omega

def sourceWord : EncodedBit.Word ((operandEncoding params) ((savedEncoding params) rest)) (width
    params) :=
  ⟨(operandSourceBit params) ((savedEncoding params) rest)⟩

def targetWord : EncodedBit.Word ((operandEncoding params) ((savedEncoding params) rest)) (width
    params) :=
  ⟨fun index => (operandSavedBit params) ((savedEncoding params) rest) (((multiplier params)
      rest).bits index)⟩

private lemma target_distinct (left right : Fin (width params)) (different : left ≠ right) :
    (((targetWord params) rest).bit left).wire ≠ (((targetWord params) rest).bit right).wire := by
  intro same
  apply different
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (ModularAddition.Controlled.selectorEncoding params).width + ((width params) - 1 -
      left.val) = (ModularAddition.Controlled.selectorEncoding params).width + ((width params) -
      1 - right.val) at positions
  have leftBound := left.isLt
  have rightBound := right.isLt
  omega

private lemma source_target_ne (left right : Fin (width params)) :
    (((sourceWord params) rest).bit left).wire ≠ (((targetWord params) rest).bit right).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (width params) - 1 - left.val = (ModularAddition.Controlled.selectorEncoding
      params).width + ((width params) - 1 - right.val) at positions
  have prefixWidth := ModularAddition.Controlled.controlledAddition_width params
  omega

def copyGates : List (GateSpec ((operandEncoding params) ((savedEncoding params) rest))) :=
  EncodedBit.Word.xorIntoGates ((sourceWord params) rest) ((targetWord params) rest)
    (fun index => (source_target_ne params) rest index index)

def copyProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) ((savedEncoding params)
        rest)).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty ((copyGates params) rest)

/-- Actual paid copy preserves the entire arbitrary accumulator/flag/caller complement. -/
lemma copy_clean (frame : (ModularAddition.Controlled.SelectedRegisters params)) (retained : Rest) :
    stepList ((copyGates params) rest) (frame, ((zeroWord params), retained)) =
      (frame, (frame.1.1.1, retained)) := by
  exact EncodedBit.Word.xorIntoStep_eq_set_of_clean
    ((sourceWord params) rest) ((targetWord params) rest) (fun index => (source_target_ne params)
        rest index index)
    (fun state => state.2.1)
    (fun state => (state.1, state.2.2))
    (fun retained word => (retained.1, (word, retained.2))) (fun _ => rfl)
    (by
      intro index state
      change state.2.1.val.testBit
        (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
      rw [WireAddress.bitIndex_littleEndianWire])
    ((target_distinct params) rest) (fun sourceIndex targetIndex =>
      ((source_target_ne params) rest sourceIndex targetIndex).symm)
    (fun _ _ => rfl) (frame, ((zeroWord params), retained)) frame.1.1.1
    (by apply Fin.ext; simp only [zeroWord, Fin.val_zero])
    (fun index => (operandSourceBit_get params) ((savedEncoding params) rest) index _)

def uncopyGates : List (GateSpec ((operandEncoding params) ((savedEncoding params) rest))) :=
  ((copyGates params) rest).reverse

def uncopyProgram : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical ((operandEncoding params) ((savedEncoding params)
        rest)).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty ((uncopyGates params) rest)

/-- The complete literal inverse clears the existing copy word for any current accumulator. -/
lemma uncopy_clean (frame : (ModularAddition.Controlled.SelectedRegisters params)) (retained :
    Rest) :
    stepList ((uncopyGates params) rest) (frame, (frame.1.1.1, retained)) =
      (frame, ((zeroWord params), retained)) :=
  (congrArg (stepList ((uncopyGates params) rest)) ((copy_clean params) rest frame
      retained)).symm.trans
    (stepList_reverse_stepList ((copyGates params) rest) (frame, ((zeroWord params), retained)))

/-- Copying on original quantum ports retains all phases of the supplied complete frame. -/
lemma copy_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) ((savedEncoding params) rest))
        ((copyProgram params) rest) environment
      (stepList ((copyGates params) rest)) :=
  realizesList (QubitLayout.canonical _) .empty ((copyGates params) rest) environment

lemma uncopy_realizes (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes ((operandEncoding params) ((savedEncoding params) rest))
        ((uncopyProgram params) rest) environment
      (stepList ((uncopyGates params) rest)) :=
  realizesList (QubitLayout.canonical _) .empty ((uncopyGates params) rest) environment

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Accumulate.Square
