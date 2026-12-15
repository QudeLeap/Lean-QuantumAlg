/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Matrix
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Branch
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Character
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Character.Low
import all QuantumAlg.Primitives.WalshHadamard.Native

/-!
# Complete measured outcomes with the unchanged low-field character

The direct circuit's actual full Kraus matrix has the original reset action
and phase. Zero high input bits simplify only the character's input argument.
Every full-width measured outcome remains arbitrary, and the normalization
still uses the complete capacity. All measured physical targets reset to zero.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

open Execution EncodedBit.WindowLookup Gate.ClassicalMask NormalizedVector
open scoped BigOperators

noncomputable section

namespace ResultFrame

variable {ctx : RuntimeCtx .quantum} {capacity : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}

/-- The full actual measurement path of a named complete physical outcome. -/
def directOutcomePath (frame : ResultFrame ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity) (outcome : Fin (2 ^ capacity)) (state : Data) :
    (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word frame.output)).Path :=
  Circuit.measurementBasisPath (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires word frame.output)
    (measuredEncodedBasis physical sameWires (resultSetConstant word outcome state))

private lemma direct_named_amplitude (physical : QubitLayout encoding.width)
    (word : EncodedBit.Word encoding capacity)
    (wordDistinct : Function.Injective fun index => (word.bit index).wire)
    (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val) :
    wordHadamardAmplitude physical word
      (physical.basisEquiv.symm (encoding.encode (resultSetConstant word outcome state)))
      (physical.basisEquiv.symm (encoding.encode state)) =
        invSqrt2 ^ capacity * WalshHadamard.walshSign outcome value := by
  rw [wordHadamardAmplitude_character]
  congr 1
  unfold wordHadamardCharacter
  calc
    _ = ∏ index : Fin capacity,
        if WalshHadamard.bit outcome index && WalshHadamard.bit value index
          then (-1 : ℂ) else 1 := by
      apply Finset.prod_congr rfl
      intro index _
      have rowValue := (encodedPhysicalBit_decide physical (word.bit index)
        (resultSetConstant word outcome state)).trans
          (resultSetConstant_get word wordDistinct outcome state index)
      have columnValue := (encodedPhysicalBit_decide physical (word.bit index) state).trans
        (reads index)
      simp only [WalshHadamard.bit, ← rowValue, ← columnValue]
      by_cases rowOne : ((physical.basisEquiv.symm
          (encoding.encode (resultSetConstant word outcome state)))
          (word.bit index).wire).val = 1 <;>
        by_cases columnOne : ((physical.basisEquiv.symm
          (encoding.encode state)) (word.bit index).wire).val = 1 <;>
          simp [rowOne, columnOne]
    _ = _ := WalshHadamard.Native.sign_product capacity outcome value

/-- The actual direct reset retains all full-width outcomes and the exact low-field phase. -/
lemma directWordKraus_ket_low (frame : ResultFrame ctx capacity)
    (owned : OwnedTarget ctx capacity) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (sameTargets : ∀ index, physical.toQuantum.wire (word.bit index).wire =
      owned.layout.wire (owned.position index))
    {fieldWidth : Nat} (within : fieldWidth ≤ capacity) (store : Store ctx)
    (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val)
    (high : Character.HighZero fieldWidth value)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (reference : Reference.Index) :
    (frame.directWordKraus (services := services) owned physical sameWires word distinct store
      (frame.directOutcomePath (services := services) physical sameWires word outcome state)
      environment Reference).applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec =
      (invSqrt2 ^ capacity * WalshHadamard.walshSign
        (Frame.Field.lowWord fieldWidth outcome) (Frame.Field.lowWord fieldWidth value)) •
        (NormalizedVector.ket (R := Register.prod ctx.register Reference)
          (measuredEncodedBasis physical sameWires
            (resultSetConstant word 0 state), reference)).vec := by
  have actual := measuredWordKraus_encoded_ket (oracles := .empty) (services := services)
    physical sameWires word distinct frame.output frame.mask environment store state
    (resultSetConstant word outcome state)
    (resultSetConstant_complement physical word distinct outcome state) reference
  have zeroed := measuredWordResetStep_set_eq_zero (oracles := .empty) (services := services)
    physical sameWires word distinct frame.output frame.outputDistinct frame.mask
    store outcome state
  rw [zeroed] at actual
  have coefficient :=
    (direct_named_amplitude physical word distinct value outcome state reads).trans
    (congrArg (fun sign : ℂ => invSqrt2 ^ capacity * sign)
      (Character.walshSign_low within outcome value high))
  have transported := congrArg
    (fun operator : HilbertOperator (Register.prod ctx.register Reference) => operator.applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec)
    (frame.directWordKraus_eq (oracles := .empty) (services := services)
      owned physical sameWires word distinct sameTargets store
      (frame.directOutcomePath (services := services) physical sameWires word outcome state)
      environment Reference)
  exact transported.trans (actual.trans
    (congrArg (fun amplitude : ℂ => amplitude •
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires
          (resultSetConstant word 0 state), reference)).vec) coefficient))

end ResultFrame

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
