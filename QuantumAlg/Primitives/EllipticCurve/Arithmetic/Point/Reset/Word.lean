/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Character
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Branch
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Character
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Matrix
import all QuantumAlg.Primitives.WalshHadamard.Native
import all QuantumAlg.Util.Nat.FixedWidth
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame.Field
import all QuantumAlg.Primitives.WalshHadamard.Mathematics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Character.Low

/-!
# Full-capacity actual reset with a low-field character and every measured outcome

The actual circuit measures and clears all capacity bits. Its ordered paths,
packed full mask, incoming Store overwrite fibers, Hidden state, History and
external Reference remain in the exact execution equation. A zero-high
computed target simplifies its sign, never its measurement normalization or
outcome space.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Word

noncomputable section

open Execution EncodedBit.WindowLookup NormalizedVector
open scoped BigOperators

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
variable (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding capacity)
    (wordDistinct : Function.Injective fun index => (word.bit index).wire)
    (output : Fin capacity → CWriteRef ctx (.finite 2))

/-- The original parallel H, ordered writes, mask packing and stored-mask X correction. -/
def circuit (mask : CWriteRef ctx (.bits capacity)) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  measuredResetWordCircuit physical sameWires word wordDistinct output mask

/-- The complete physical outcome is written only into the original measured word. -/
def namedOutcome (outcome : Fin (2 ^ capacity)) (state : Data) : Data :=
  resultSetConstant word outcome state

/-- The original ordered capacity-bit measurement path of a complete named outcome. -/
def outcomePath (outcome : Fin (2 ^ capacity)) (state : Data) :
    (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
      (resultReadouts physical sameWires word output)).Path :=
  Circuit.measurementBasisPath (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts physical sameWires word output)
    (measuredEncodedBasis physical sameWires (namedOutcome word outcome state))

/-- The actual postmeasurement Store, retaining all incoming overwrite fibers. -/
def nextStore (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (outcome : Fin (2 ^ capacity)) (state : Data) : Store ctx :=
  measuredWordFinalStore (oracles := .empty) (services := services)
    physical sameWires word output mask store
    (outcomePath (services := services) physical sameWires word output outcome state)

include wordDistinct in
lemma nextStore_mask (outputDistinct : Function.Injective fun index => (output index).key)
    (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (outcome : Fin (2 ^ capacity)) (state : Data) :
    resultConstant ((nextStore (services := services) physical sameWires word output
      mask store outcome state).read (.storage mask.toCStorageRef)) = outcome := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [resultConstant_testBit]
  exact (measuredWordFinalStore_bit_encoded (oracles := .empty) (services := services)
    physical sameWires word output outputDistinct mask store
    (namedOutcome word outcome state) index).trans
      (resultSetConstant_get word wordDistinct outcome state index)

/-- The original physical correction uses the same stored complete measured mask. -/
def resetState (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx) (state : Data) : Data :=
  measuredWordResetStep (oracles := .empty) (services := services)
    physical sameWires word output mask store state

include wordDistinct in
lemma resetState_namedOutcome (outputDistinct : Function.Injective fun index => (output index).key)
    (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (outcome : Fin (2 ^ capacity)) (state : Data) :
    resetState (services := services) physical sameWires word output mask store
      (namedOutcome word outcome state) = namedOutcome word 0 state :=
  measuredWordResetStep_set_eq_zero physical sameWires word wordDistinct output outputDistinct
    mask store outcome state

include wordDistinct in
lemma resetState_bit_zero (outputDistinct : Function.Injective fun index => (output index).key)
    (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx) (state : Data)
    (index : Fin capacity) :
    (word.bit index).get (resetState (services := services) physical sameWires word output
      mask store state) = false :=
  measuredWordResetStep_zero physical sameWires word wordDistinct output outputDistinct
    mask store state index

lemma resetState_other (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (observed : EncodedBit encoding) (outside : ∀ index, (word.bit index).wire ≠ observed.wire)
    (state : Data) :
    observed.get (resetState (services := services) physical sameWires word output
      mask store state) =
      observed.get state :=
  EncodedBit.Word.xorConstantStep_get_observed_of_target_ne word _ observed outside state

include wordDistinct in
private lemma named_amplitude (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val) :
    wordHadamardAmplitude physical word
      (physical.basisEquiv.symm (encoding.encode (namedOutcome word outcome state)))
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
        (namedOutcome word outcome state)).trans
          (resultSetConstant_get word wordDistinct outcome state index)
      have columnValue := (encodedPhysicalBit_decide physical (word.bit index) state).trans
        (reads index)
      simp only [WalshHadamard.bit, ← rowValue, ← columnValue]
      by_cases rowOne : ((physical.basisEquiv.symm
          (encoding.encode (namedOutcome word outcome state))) (word.bit index).wire).val = 1 <;>
        by_cases columnOne : ((physical.basisEquiv.symm
          (encoding.encode state)) (word.bit index).wire).val = 1 <;>
          simp [rowOne, columnOne]
    _ = _ := WalshHadamard.Native.sign_product capacity outcome value

/-- The same actual complete-path Kraus operator retained by execution. -/
def branchOperator (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (outcome : Fin (2 ^ capacity)) (state : Data)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator (Register.prod ctx.register Reference) :=
  measuredWordKraus physical sameWires word wordDistinct output mask store
    (outcomePath (services := services) physical sameWires word output outcome state)
    environment Reference

lemma branchOperator_ket_low {fieldWidth : Nat} (within : fieldWidth ≤ capacity)
    (outputDistinct : Function.Injective fun index => (output index).key)
    (mask : CWriteRef ctx (.bits capacity)) (store : Store ctx)
    (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, (word.bit index).get state = value.val.testBit index.val)
    (high : Character.HighZero fieldWidth value)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (reference : Reference.Index) :
    (branchOperator (services := services) physical sameWires word wordDistinct output
      mask store outcome state environment Reference).applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis physical sameWires state, reference)).vec =
      (invSqrt2 ^ capacity * WalshHadamard.walshSign
        (Frame.Field.lowWord fieldWidth outcome) (Frame.Field.lowWord fieldWidth value)) •
        (NormalizedVector.ket (R := Register.prod ctx.register Reference)
          (measuredEncodedBasis physical sameWires
            (namedOutcome word 0 state), reference)).vec := by
  have actual := measuredWordKraus_encoded_ket (oracles := .empty) (services := services)
    physical sameWires word wordDistinct output mask environment store state
    (namedOutcome word outcome state)
    (resultSetConstant_complement physical word wordDistinct outcome state) reference
  have zeroed := resetState_namedOutcome (services := services) physical sameWires word
    wordDistinct output outputDistinct mask store outcome state
  change measuredWordResetStep (oracles := .empty) (services := services)
    physical sameWires word output mask store (namedOutcome word outcome state) = _ at zeroed
  rw [zeroed] at actual
  exact actual.trans (congrArg (fun coefficient : ℂ => coefficient •
    (NormalizedVector.ket (R := Register.prod ctx.register Reference)
      (measuredEncodedBasis physical sameWires (namedOutcome word 0 state), reference)).vec)
      ((named_amplitude physical word wordDistinct value outcome state reads).trans
        (congrArg (fun sign : ℂ => invSqrt2 ^ capacity * sign)
          (Character.walshSign_low within outcome value high))))

lemma circuit_block_matrix (mask : CWriteRef ctx (.bits capacity))
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model
      services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      (circuit (services := services) physical sameWires word wordDistinct output mask).Path)))
    (row column : (Register.prod ctx.register Reference).Index) :
    (((circuit physical sameWires word wordDistinct output mask).execute environment Reference
      state).block result).matrix row column =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ path,
        if measuredWordRecord (oracles := .empty) (services := services)
            physical sameWires word wordDistinct output mask original path = result then
          (measuredWordKraus (oracles := .empty) (services := services)
            physical sameWires word wordDistinct output mask original.1 path
              environment.quantum Reference * (state.block original).matrix *
            (measuredWordKraus (oracles := .empty) (services := services)
              physical sameWires word wordDistinct output mask original.1 path
                environment.quantum Reference).conjTranspose) row column
        else 0 := by
  refine (measuredResetWordCircuit_block_matrix (oracles := .empty) (services := services)
    physical sameWires word wordDistinct output mask environment state result row column).trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro path _
  by_cases same : measuredWordRecord (oracles := .empty) (services := services)
      physical sameWires word wordDistinct output mask original path = result
  · rw [ite_eq_left same, ite_eq_left same]
  · rw [ite_eq_right same, ite_eq_right same]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Word
