/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Composition.Control.Record
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Target.Centering.Layout

/-!
# Actual stored comparisons and native centered-target arithmetic

Self-XOR initializes the original scratch before the zero test. The original
modulus is then copied and halved, and the actual second comparison is stored.
Both actual comparison bits select native subtraction or complement/increment
in the same chronological Circuit interpreter.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeTarget

open Execution
open ClassicalRoutines

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

/-- Native zero comparison against the original scratch word after its actual initialization. -/
def zeroOp (refs : Refs ctx width) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width)) .bit ctx ctx :=
  .wordBinary .equal width ctx (.product refs.a (writeInput refs.scratch)) refs.isZero

/-- Native copy of the original modulus into the original scratch word. -/
def copyOp (refs : Refs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .copy width ctx refs.modulus refs.scratch

/-- Native strict comparison with the actual halved modulus in the original scratch word. -/
def belowOp (refs : Refs ctx width) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width)) .bit ctx ctx :=
  .wordBinary .lessThan width ctx (.product refs.a (writeInput refs.scratch)) refs.belowHalf

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Actual scratch initialization, zero test, modulus copy, halving and strict half comparison. -/
def prepareInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (Word.PowerOfTwo.clearOp refs.scratch))
    (.seq (BitWord.instruction (execution := model) (zeroOp refs))
      (.seq (BitWord.instruction (execution := model) (copyOp refs))
        (.seq (BitWord.instruction (execution := model) (Word.Split.shiftOp refs.scratch))
          (BitWord.instruction (execution := model) (belowOp refs)))))

/-- The actual chronological five-instruction comparison store. -/
def prepareStore {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (refs : Refs ctx width) (store : Store ctx) : Store ctx :=
  let cleared := store.applyOp (Word.PowerOfTwo.clearOp refs.scratch)
  let tested := cleared.applyOp (zeroOp refs)
  let copied := tested.applyOp (copyOp refs)
  let halved := copied.applyOp (Word.Split.shiftOp refs.scratch)
  halved.applyOp (belowOp refs)

/-- The actual comparison store and all five native instruction paths. -/
def prepareStep (refs : Refs ctx width) (store : Store ctx) : Store ctx × (prepareInto refs).Path :=
  let cleared := BitWord.instructionStep (execution := model)
    (Word.PowerOfTwo.clearOp refs.scratch) store
  let tested := BitWord.instructionStep (execution := model) (zeroOp refs) cleared.1
  let copied := BitWord.instructionStep (execution := model) (copyOp refs) tested.1
  let halved := BitWord.instructionStep (execution := model)
    (Word.Split.shiftOp refs.scratch) copied.1
  let compared := BitWord.instructionStep (execution := model) (belowOp refs) halved.1
  (compared.1, (cleared.2, (tested.2, (copied.2, (halved.2, compared.2)))))

/-- Native raw subtraction of actual supplied words into the original centered output. -/
def subOp {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (refs : Refs ctx width) (left right : CInputRef ctx (.unsignedWord width)) :
    ClassicalOp (.product (.unsignedWord width) (.unsignedWord width))
      (.unsignedWord width) ctx ctx :=
  .wordBinary .sub width ctx (.product left right) refs.output

/-- Native complement of the actual original coordinate into the centered output. -/
def complementOp {kind : ProblemKind} {ctx : RuntimeCtx kind} (refs : Refs ctx width) :
    ClassicalOp (.unsignedWord width) (.unsignedWord width) ctx ctx :=
  .wordUnary .complement width ctx refs.a refs.output

/-- Actual native raw negation of the original coordinate into the centered output. -/
def negateInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (complementOp refs))
    (BitWord.instruction (execution := model) (Word.PowerOfTwo.incrementOp refs.output))

/-- The actual complement/increment store and both chronological instruction paths. -/
def negateStep (refs : Refs ctx width) (store : Store ctx) : Store ctx × (negateInto refs).Path :=
  let complemented := BitWord.instructionStep (execution := model) (complementOp refs) store
  let incremented := BitWord.instructionStep (execution := model)
    (Word.PowerOfTwo.incrementOp refs.output) complemented.1
  (incremented.1, (complemented.2, incremented.2))

/-- The stored half comparison selects one of the two fixed native arithmetic arms. -/
def halfInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.belowHalf) (negateInto refs)
    (BitWord.instruction (execution := model) (subOp refs refs.modulus refs.a))

/-- Actual selected store and every path of its fixed half-comparison arm. -/
def halfStep (refs : Refs ctx width) (store : Store ctx) : Store ctx × (halfInto refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.belowHalf) (negateInto refs)
    (BitWord.instruction (execution := model) (subOp refs refs.modulus refs.a))
    (negateStep refs)
    (BitWord.instructionStep (execution := model) (subOp refs refs.modulus refs.a)) store

/-- The actual selected store follows the original half-comparison result. -/
lemma halfStep_store (refs : Refs ctx width) (store : Store ctx) :
    (halfStep refs store).1 =
      if (store.read (writeInput refs.belowHalf)).toBool then (negateStep refs store).1
      else store.applyOp (subOp refs refs.modulus refs.a) := by
  rw [halfStep, Circuit.ifBitStoreRecord_store]
  rfl

/-- The stored zero comparison selects self-subtraction or the nested fixed half comparison. -/
def finishInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .ifBit (writeInput refs.isZero)
    (BitWord.instruction (execution := model) (subOp refs refs.a refs.a)) (halfInto refs)

/-- Actual selected store and every path of the original final arithmetic. -/
def finishStep (refs : Refs ctx width) (store : Store ctx) : Store ctx × (finishInto refs).Path :=
  Circuit.ifBitStoreRecord (writeInput refs.isZero)
    (BitWord.instruction (execution := model) (subOp refs refs.a refs.a)) (halfInto refs)
    (BitWord.instructionStep (execution := model) (subOp refs refs.a refs.a))
    (halfStep refs) store

/-- The actual selected store follows the original zero-test result. -/
lemma finishStep_store (refs : Refs ctx width) (store : Store ctx) :
    (finishStep refs store).1 =
      if (store.read (writeInput refs.isZero)).toBool then store.applyOp (subOp refs refs.a refs.a)
      else (halfStep refs store).1 := by
  rw [finishStep, Circuit.ifBitStoreRecord_store]
  rfl

/-- Original actual centered-target loading with explicit native scratch initialization. -/
def centeredTargetInto (refs : Refs ctx width) : Circuit model ctx ctx :=
  .seq (prepareInto refs) (finishInto refs)

/-- The actual stored comparison results feed the actual selected centered arithmetic. -/
def centeredTargetStep (refs : Refs ctx width) (store : Store ctx) :
    Store ctx × (centeredTargetInto refs).Path :=
  let prepared := prepareStep refs store
  let finished := finishStep refs prepared.1
  (finished.1, (prepared.2, finished.2))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeTarget
