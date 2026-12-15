/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification
import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.RoundedDiv.Layout
import all QuantumAlg.Components.Classical.NumberTheory.SignedWord.Classification.Normalization

/-!
# Actual rounded signed division

The native circuit obtains a sign and unsigned magnitude, widens the
operands, forms the corrected dividend, performs one quotient-and-remainder
instruction, and restores the quotient's sign. The original caller supplies
all cells. No initialized scratch, extra allocation, or alternative routine
interpreter is used. The two rounding branches retain the same nearest-integer
formulas, including the negative tie correction.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.SignedWord.RoundedDiv

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Copy the actual normalized magnitude into its one-bit-wider dividend cell. -/
def resizeMagnitudeOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord (width + 1)) ctx ctx :=
  .wordResize width (width + 1) ctx (writeInput refs.magnitude) refs.wideNumerator

/-- Double the widened magnitude in the actual dividend cell. -/
def doubleNumeratorOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .shiftLeft (width + 1) ctx (writeInput refs.wideNumerator) refs.wideNumerator

/-- Resize the original positive denominator into its actual wider cell. -/
def resizeDenominatorOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord (width + 1)) ctx ctx :=
  .wordResize width (width + 1) ctx refs.denominator refs.wideDenominator

/-- Add the widened denominator to the doubled magnitude. -/
def addDenominatorOp (refs : BodyRefs ctx width) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.unsignedWord (width + 1)) ctx ctx :=
  .wordBinary .add (width + 1) ctx
    (.product (writeInput refs.wideNumerator) (writeInput refs.wideDenominator)) refs.wideNumerator

/-- Correct negative nearest-integer ties by subtracting one from the actual dividend. -/
def correctNumeratorOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .decrement (width + 1) ctx (writeInput refs.wideNumerator) refs.wideNumerator

/-- The divisor in the nearest-integer formula is twice the original denominator. -/
def doubleDenominatorOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .shiftLeft (width + 1) ctx (writeInput refs.wideDenominator) refs.wideDenominator

/-- The one real quotient-and-remainder instruction. -/
def divideOp (refs : BodyRefs ctx width) :
    ClassicalOp (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1)))
      (.product (.unsignedWord (width + 1)) (.unsignedWord (width + 1))) ctx ctx :=
  .divRem (width + 1) (width + 1) ctx
    (.product (writeInput refs.wideNumerator) (writeInput refs.wideDenominator)) refs.division

/-- Read the actual quotient field and truncate it into the raw output word. -/
def resizeQuotientOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord width) ctx ctx :=
  .wordResize (width + 1) width ctx (.first (writeInput refs.division)) refs.output

/-- First native instruction of the final two's-complement sign restoration. -/
def complementOutputOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .complement width ctx (writeInput refs.output) refs.output

/-- Second native instruction of the final sign restoration. -/
def incrementOutputOp (refs : BodyRefs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .increment width ctx (writeInput refs.output) refs.output

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Actual sign classification and magnitude normalization accept arbitrary initial scratch. -/
def normalizeMagnitude (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  SignedWord.normalizeMagnitude (model := model) refs.numerator refs.negative refs.magnitude

/-- The actual resize and doubling of the normalized magnitude. -/
def widenMagnitude (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (resizeMagnitudeOp refs)) (BitWord.instruction
    (execution := model) (doubleNumeratorOp refs))

/-- The actual original-denominator resize. -/
def widenDenominator (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  BitWord.instruction (execution := model) (resizeDenominatorOp refs)

/-- The complete overwrite-safe prefix before the signed rounding correction. -/
def prepare (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .seq (normalizeMagnitude (model := model) refs) (.seq (widenMagnitude (model := model) refs)
    (widenDenominator (model := model) refs))

/-- Only the negative stored flag enables the one-unit dividend correction. -/
def correctionChoice (refs : BodyRefs ctx width) : CShape.Value .bit → Circuit model ctx ctx
  | .bit false => .id ctx
  | .bit true => BitWord.instruction (execution := model) (correctNumeratorOp refs)

/-- Select the fixed decrement or identity using the existing negative bit. -/
def correctionInto (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.negative) (correctionChoice (model := model) refs (.bit true))
    (correctionChoice (model := model) refs (.bit false))

/-- Real addition, stored-result correction and divisor doubling. -/
def roundingArm (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (addDenominatorOp refs))
    (.seq (correctionInto (model := model) refs)
      (BitWord.instruction (execution := model) (doubleDenominatorOp refs)))

/-- Execute the actual quotient-and-remainder instruction. -/
def divide (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  BitWord.instruction (execution := model) (divideOp refs)

/-- Select sign restoration from the actual stored sign of the original numerator. -/
def restoreChoice (refs : BodyRefs ctx width) : CShape.Value .bit → Circuit model ctx ctx
  | .bit false => .id ctx
  | .bit true => .seq (BitWord.instruction (execution := model) (complementOutputOp refs))
      (BitWord.instruction (execution := model) (incrementOutputOp refs))

/-- Select the fixed two-instruction restoration or identity using the existing sign bit. -/
def restoreInto (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.negative) (restoreChoice (model := model) refs (.bit true))
    (restoreChoice (model := model) refs (.bit false))

/-- Resize the actual quotient and conditionally restore its sign. -/
def finish (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (resizeQuotientOp refs))
    (restoreInto (model := model) refs)

/-- The complete actual signed nearest-division circuit, with no scratch reset prefix. -/
def body (refs : BodyRefs ctx width) : Circuit model ctx ctx :=
  .seq (prepare (model := model) refs) (.seq (roundingArm (model := model) refs) (.seq (divide
    (model := model) refs) (finish (model := model) refs)))

/-- The three real wider-word writes following the actual normalization prefix. -/
def prepareStep (refs : BodyRefs ctx width) (store : Store ctx) :
    Store ctx × (prepare (model := model) refs).Path :=
  let normalized := normalizationStep (model := model) refs.numerator refs.negative refs.magnitude
    store
  let resized := BitWord.instructionStep (execution := model) (resizeMagnitudeOp refs) normalized.1
  let doubled := BitWord.instructionStep (execution := model) (doubleNumeratorOp refs) resized.1
  let denominator := BitWord.instructionStep (execution := model) (resizeDenominatorOp refs)
    doubled.1
  (denominator.1, (normalized.2, ((resized.2, doubled.2), denominator.2)))

/-- Store update and instruction path of the chosen dividend correction. -/
def correctionStep (refs : BodyRefs ctx width) (flag : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (correctionChoice (model := model) refs flag).Path :=
  match flag with
  | .bit false => (store, ())
  | .bit true => BitWord.instructionStep (execution := model) (correctNumeratorOp refs) store

/-- The actual fixed dividend correction and its complete selected path. -/
def selectCorrectionStep (refs : BodyRefs ctx width) (store : Store ctx) :
    Store ctx × (correctionInto (model := model) refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.negative)
    (correctionChoice (model := model) refs (.bit true))
    (correctionChoice (model := model) refs (.bit false))
    (correctionStep (model := model) refs (.bit true))
    (correctionStep (model := model) refs (.bit false)) store

/-- The fixed dividend correction returns the original signed arithmetic update. -/
lemma selectCorrectionStep_store (refs : BodyRefs ctx width) (store : Store ctx) :
    (selectCorrectionStep (model := model) refs store).1 =
      (correctionStep (model := model) refs (store.read (writeInput refs.negative)) store).1 := by
  rw [selectCorrectionStep, Circuit.ifBitStoreRecord_store]
  cases store.read (writeInput refs.negative) with
  | bit flag => cases flag <;> rfl

/-- The actual path records the stored sign at dividend correction. -/
lemma selectCorrectionStep_negative (refs : BodyRefs ctx width) (store : Store ctx) :
    SignedWord.selectedNegative (selectCorrectionStep (model := model) refs store).2 =
      (store.read (writeInput refs.negative)).toBool :=
  SignedWord.ifBitStoreRecord_negative (writeInput refs.negative) _ _ _ _ store

/-- Actual chronological stores and selected path in the dividend/divisor preparation. -/
def roundingStep (refs : BodyRefs ctx width) (store : Store ctx) :
    Store ctx × (roundingArm (model := model) refs).Path :=
  let added := BitWord.instructionStep (execution := model) (addDenominatorOp refs) store
  let corrected := selectCorrectionStep (model := model) refs added.1
  let doubled := BitWord.instructionStep (execution := model) (doubleDenominatorOp refs) corrected.1
  (doubled.1, (added.2, (corrected.2, doubled.2)))

/-- Actual stores and instruction path of the selected quotient-sign restoration. -/
def restoreStep (refs : BodyRefs ctx width) (flag : CShape.Value .bit) (store : Store ctx) :
    Store ctx × (restoreChoice (model := model) refs flag).Path :=
  match flag with
  | .bit false => (store, ())
  | .bit true =>
      let complemented := BitWord.instructionStep (execution := model) (complementOutputOp refs)
        store
      let incremented := BitWord.instructionStep (execution := model) (incrementOutputOp refs)
        complemented.1
      (incremented.1, (complemented.2, incremented.2))

/-- The actual fixed quotient restoration and its complete selected path. -/
def selectRestoreStep (refs : BodyRefs ctx width) (store : Store ctx) :
    Store ctx × (restoreInto (model := model) refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.negative)
    (restoreChoice (model := model) refs (.bit true))
    (restoreChoice (model := model) refs (.bit false))
    (restoreStep (model := model) refs (.bit true))
    (restoreStep (model := model) refs (.bit false)) store

/-- The fixed quotient restoration returns the original signed arithmetic update. -/
lemma selectRestoreStep_store (refs : BodyRefs ctx width) (store : Store ctx) :
    (selectRestoreStep (model := model) refs store).1 =
      (restoreStep (model := model) refs (store.read (writeInput refs.negative)) store).1 := by
  rw [selectRestoreStep, Circuit.ifBitStoreRecord_store]
  cases store.read (writeInput refs.negative) with
  | bit flag => cases flag <;> rfl

/-- The actual path records the stored sign at quotient restoration. -/
lemma selectRestoreStep_negative (refs : BodyRefs ctx width) (store : Store ctx) :
    SignedWord.selectedNegative (selectRestoreStep (model := model) refs store).2 =
      (store.read (writeInput refs.negative)).toBool :=
  SignedWord.ifBitStoreRecord_negative (writeInput refs.negative) _ _ _ _ store

/-- Actual quotient resize followed by the branch that reads the retained sign. -/
def finishStep (refs : BodyRefs ctx width) (store : Store ctx) :
    Store ctx × (finish (model := model) refs).Path :=
  let resized := BitWord.instructionStep (execution := model) (resizeQuotientOp refs) store
  let restored := selectRestoreStep (model := model) refs resized.1
  (restored.1, (resized.2, restored.2))

/-- The concrete native store updates and complete path used by the actual division body. -/
def bodyStep (refs : BodyRefs ctx width) (store : Store ctx) : Store ctx × (body (model := model)
  refs).Path :=
  let prepared := prepareStep (model := model) refs store
  let rounded := roundingStep (model := model) refs prepared.1
  let divided := BitWord.instructionStep (execution := model) (divideOp refs) rounded.1
  let finished := finishStep (model := model) refs divided.1
  (finished.1, (prepared.2, (rounded.2, (divided.2, finished.2))))

/-- The real division path records its magnitude selection. -/
def bodyMagnitudeNegative (refs : BodyRefs ctx width)
    (path : (body (model := model) refs).Path) : Bool :=
  SignedWord.magnitudeNegative (model := model) refs.numerator (writeInput refs.negative)
    refs.magnitude path.1.1.2

/-- The real division path records its dividend correction. -/
def bodyCorrectionNegative (refs : BodyRefs ctx width)
    (path : (body (model := model) refs).Path) : Bool :=
  SignedWord.selectedNegative path.2.1.2.1

/-- The real division path records its final quotient restoration. -/
def bodyRestoreNegative (refs : BodyRefs ctx width)
    (path : (body (model := model) refs).Path) : Bool :=
  SignedWord.selectedNegative path.2.2.2.2

end

end QuantumAlg.ClassicalRoutines.NumberTheory.SignedWord.RoundedDiv
