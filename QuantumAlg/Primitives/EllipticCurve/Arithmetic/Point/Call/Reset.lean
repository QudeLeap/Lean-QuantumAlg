/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Character.Full

/-!
# Complete reset blocks in the shared point call

The common call measures and corrects its actual owned numerator positions.
Every original Store fiber contributes with the real recorded path and full
physical Kraus operator. Complete encodings identify that operator with the
full-capacity character, including arbitrary nonzero high input and outcome
bits and arbitrary correlations with the external reference.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution Gate.ClassicalMask EncodedBit.WindowLookup
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx)

/-- The corrected target is the same complete word placed in the actual existing owned entry. -/
def resetTarget : OwnedTarget ctx capacity :=
  layout.bank.placedWordTarget layout.physical (layout.words .numerator)
    layout.resultPositions layout.resultPlacement

/-- Only the actual full-capacity measurement outcomes index these branches. -/
abbrev ResetOutcome :=
  (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (classicalOracles := services) (allowAllocation := false)
    (resultReadouts layout.physical layout.sameWires
      (layout.words .numerator) layout.results.output)).Path

/-- The same direct correction, measurement projector and H layer form the actual branch. -/
def resetKraus (store : Store ctx) (path : ResetOutcome (services := services) layout)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    HilbertOperator (Register.prod ctx.register Reference) :=
  layout.results.directWordKraus (services := services) (resetTarget layout)
    layout.physical layout.sameWires (layout.words .numerator) (wordDistinct layout .numerator)
    store path environment Reference

/-- The actual returned Store contains every bit of the full outcome used by phase feedback. -/
lemma reset_record_mask {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : Fin (2 ^ capacity)) (seed : Data) :
    resultConstant
      ((layout.results.directWordRecord (oracles := .empty) (services := services)
        (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
        (wordDistinct layout .numerator) original
        (layout.results.directOutcomePath (services := services) layout.physical layout.sameWires
          (layout.words .numerator) outcome seed)).1.read
            (.storage layout.results.mask.toCStorageRef)) = outcome := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  rw [resultConstant_testBit]
  have packed := measuredWordFinalStore_bit_encoded (oracles := .empty) (services := services)
    layout.physical layout.sameWires (layout.words .numerator) layout.results.output
    layout.results.outputDistinct layout.results.mask original.1
    (resultSetConstant (layout.words .numerator) outcome seed) index
  exact packed.trans
    (resultSetConstant_get (layout.words .numerator) (wordDistinct layout .numerator)
      outcome seed index)

/-- Complete reset blocks retain all overwritten Store fibers and real new history. -/
lemma reset_block_matrix
    (environment : (Control.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History ×
      (reset (services := services) layout).Path)))
    (row column : (Register.prod ctx.register Reference).Index) :
    (((reset layout).execute environment Reference state).block result).matrix row column =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ path : ResetOutcome (services := services) layout,
          if layout.results.directWordRecord (oracles := .empty) (services := services)
              (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
              (wordDistinct layout .numerator) original path = result then
            (resetKraus layout original.1 path environment.quantum Reference *
              (state.block original).matrix *
              (resetKraus layout original.1 path environment.quantum Reference).conjTranspose)
                row column
          else 0 := by
  have actual := layout.results.directReset_block_matrix (oracles := .empty)
    (services := services) (resetTarget layout) layout.physical layout.sameWires
    (layout.words .numerator) (wordDistinct layout .numerator)
    environment (Reference := Reference) (History := History) state result row column
  refine (congrArg (fun output => (output.block result).matrix row column)
    (reset_execute layout environment Reference state)).trans (actual.trans ?_)
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro path _
  by_cases selected : layout.results.directWordRecord (oracles := .empty) (services := services)
      (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
      (wordDistinct layout .numerator) original path = result
  · simp only [selected, resetKraus]
  · simp only [selected, ite_false]

/-- The complete actual input word contributes its complete measured-mask character. -/
lemma resetKraus_ket (store : Store ctx) (value outcome : Fin (2 ^ capacity)) (state : Data)
    (reads : ∀ index, ((layout.words .numerator).bit index).get state =
      value.val.testBit index.val)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (reference : Reference.Index) :
    (resetKraus (services := services) layout store
      (layout.results.directOutcomePath (services := services) layout.physical layout.sameWires
        (layout.words .numerator) outcome state) environment Reference).applyVec
      (NormalizedVector.ket (R := Register.prod ctx.register Reference)
        (measuredEncodedBasis layout.physical layout.sameWires state, reference)).vec =
      (NormalizedVector.invSqrt2 ^ capacity * WalshHadamard.walshSign outcome value) •
        (NormalizedVector.ket (R := Register.prod ctx.register Reference)
          (measuredEncodedBasis layout.physical layout.sameWires
            (resultSetConstant (layout.words .numerator) 0 state), reference)).vec :=
  layout.results.directWordKraus_ket_full (services := services)
    (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
    (wordDistinct layout .numerator)
    (layout.bank.placedWordTarget_sameTargets layout.physical (layout.words .numerator)
      layout.resultPositions layout.resultPlacement)
    store value outcome state reads environment reference

/-- A complete ambient encoding gives equality of the full operator on every mixed state. -/
lemma resetKraus_eq_character (complete : Function.Surjective encoding.encode)
    (store : Store ctx) (outcome : Fin (2 ^ capacity)) (seed : Data)
    (environment : OracleModel.empty.Interpretation) (Reference : Register) :
    resetKraus (services := services) layout store
      (layout.results.directOutcomePath (services := services) layout.physical layout.sameWires
        (layout.words .numerator) outcome seed) environment Reference =
      Reset.Storage.ResultFrame.lowCharacterKraus layout.physical layout.sameWires
        (layout.words .numerator) capacity outcome Reference :=
  layout.results.directWordKraus_eq_full_character (services := services)
    (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
    (wordDistinct layout .numerator)
    (layout.bank.placedWordTarget_sameTargets layout.physical (layout.words .numerator)
      layout.resultPositions layout.resultPlacement)
    complete store outcome seed environment Reference

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
