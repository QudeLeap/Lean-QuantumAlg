/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Specialization
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Correctness
import all QuantumAlg.Util.Classical.EllipticCurve.ScalarMul
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Scalar multiples returned by the actual runtime program

The same stored p and a describe each complete classical addition. The
ordinary scalar-prefix invariant follows the existing mathematical evaluator,
including zero scalars and infinity. The final theorem identifies the entire
returned Store as one canonical point write, not only its point projection.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

private lemma addStep_represents (curve : CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width)) (output : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = curve.field.modulus)
    (actualA : entry.1.read curveA = Add.Native.doublingCurveAWord curve)
    (P Q : Pure.Point curve) (leftRep : PointRepresents curve (entry.1.read left) P)
    (rightRep : PointRepresents curve (entry.1.read right) Q) :
    PointRepresents curve
      ((Add.Native.Runtime.addIntoStep (environment := environment) curve.field modulus curveA
        left right output entry).1.1.read (Add.Native.classifierRead output))
      (ClassicalAlgorithms.EllipticCurve.Add.eval curve P Q) := by
  rw [Add.Native.Runtime.addIntoStep_store_original curve modulus curveA left right output
    entry.1 entry.2 actualModulus actualA]
  exact (Store.read_write_same entry.1 output _).symm ▸
    Add.Native.additionOutputValue_represents curve _ _ P Q leftRep rightRep

private lemma scalarSlotStep_represents_msbStep (curve : CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (entry : Store ctx × model.HiddenState)
    (base accumulated : Pure.Point curve) (bit : Bool)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = curve.field.modulus)
    (actualA : entry.1.read curveA = Add.Native.doublingCurveAWord curve)
    (aFree : accumulator.key ∉ curveA.storageKeys)
    (bitsFree : accumulator.key ∉ bits.storageKeys)
    (pointFree : accumulator.key ∉ point.storageKeys)
    (baseRep : PointRepresents curve (entry.1.read point) base)
    (partialRep : PointRepresents curve (entry.1.read (Add.Native.classifierRead accumulator))
      accumulated)
    (bitValue : (entry.1.read (.vectorGet bits index)).toBool = bit) :
    PointRepresents curve
      ((scalarSlotStep (environment := environment) curve.field modulus curveA bits point
        accumulator index entry).1.1.read (Add.Native.classifierRead accumulator))
      (ClassicalAlgorithms.EllipticCurve.ScalarMul.msbStep curve base accumulated bit) := by
  let doubled := (Add.Native.Runtime.addIntoStep (environment := environment) curve.field
    modulus curveA (Add.Native.classifierRead accumulator)
    (Add.Native.classifierRead accumulator) accumulator entry).1
  have retained {shape : CShape} (observed : CInputRef ctx shape)
      (free : accumulator.key ∉ observed.storageKeys) :
      doubled.1.read observed = entry.1.read observed :=
    Add.Native.Runtime.addInto_preserves_read curve.field modulus curveA _ _ accumulator
      entry.1 entry.2 actualModulus observed free
  have doubledModulus : (doubled.1.read (Add.Native.classifierRead modulus)).toNat =
      curve.field.modulus := (congrArg CShape.Value.toNat
        (retained (Add.Native.classifierRead modulus)
          (accumulator_not_modulus accumulator modulus))).trans actualModulus
  have doubledA : doubled.1.read curveA = Add.Native.doublingCurveAWord curve :=
    (retained curveA aFree).trans actualA
  have doubledRep : PointRepresents curve
      (doubled.1.read (Add.Native.classifierRead accumulator))
      (ClassicalAlgorithms.EllipticCurve.Double.eval curve accumulated) :=
    addStep_represents curve modulus curveA _ _ accumulator entry actualModulus actualA
      accumulated accumulated partialRep partialRep
  have doubledBase : PointRepresents curve (doubled.1.read point) base := by
    rw [retained point pointFree]
    exact baseRep
  have selectedBit : (doubled.1.read (.vectorGet bits index)).toBool = bit :=
    (congrArg CShape.Value.toBool (retained (.vectorGet bits index) bitsFree)).trans bitValue
  rw [scalarSlotStep_store]
  change PointRepresents curve
    ((if (doubled.1.read (.vectorGet bits index)).toBool then
      (Add.Native.Runtime.addIntoStep (environment := environment) curve.field modulus curveA
        (Add.Native.classifierRead accumulator) point accumulator doubled).1.1
      else doubled.1).read (Add.Native.classifierRead accumulator)) _
  rw [selectedBit]
  cases bit with
  | false =>
      simpa only [ClassicalAlgorithms.EllipticCurve.ScalarMul.msbStep,
        Bool.false_eq_true, ↓reduceIte] using doubledRep
  | true =>
      simpa only [ClassicalAlgorithms.EllipticCurve.ScalarMul.msbStep, ↓reduceIte] using
        addStep_represents curve modulus curveA _ point accumulator doubled
          doubledModulus doubledA _ base doubledRep doubledBase

/-- All actual scalar slots compute the existing natural scalar action. -/
lemma scalarStep_represents_eval (curve : CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState)
    (input : ClassicalAlgorithms.EllipticCurve.ScalarMul.Input curve scalarWidth)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = curve.field.modulus)
    (actualA : entry.1.read curveA = Add.Native.doublingCurveAWord curve)
    (aFree : accumulator.key ∉ curveA.storageKeys)
    (bitsFree : accumulator.key ∉ bits.storageKeys)
    (pointFree : accumulator.key ∉ point.storageKeys)
    (scalarRep : ∀ index, (entry.1.read (.vectorGet bits index)).toBool =
      ClassicalAlgorithms.EllipticCurve.ScalarMul.scalarBit input.scalar index)
    (pointRep : PointRepresents curve (entry.1.read point) input.point) :
    PointRepresents curve
      ((scalarStep (environment := environment) curve.field modulus curveA bits point
        accumulator entry).1.1.read (Add.Native.classifierRead accumulator))
      (input.scalar.val • input.point) := by
  let Invariant (processed : Nat) (current : Store ctx × model.HiddenState) : Prop :=
    (current.1.read (Add.Native.classifierRead modulus)).toNat = curve.field.modulus ∧
      current.1.read curveA = Add.Native.doublingCurveAWord curve ∧
      current.1.read bits = entry.1.read bits ∧ current.1.read point = entry.1.read point ∧
      PointRepresents curve (current.1.read (Add.Native.classifierRead accumulator))
        (ClassicalAlgorithms.EllipticCurve.ScalarMul.partialEval curve input processed)
  have advance : ∀ (index : Fin scalarWidth) current, Invariant index.val current →
      Invariant (index.val + 1) (scalarSlotStep (environment := environment) curve.field
        modulus curveA bits point accumulator index current).1 := by
    intro index current established
    have retained {shape : CShape} (observed : CInputRef ctx shape)
        (free : accumulator.key ∉ observed.storageKeys) :=
      scalarSlotStep_preserves_read (environment := environment) curve.field modulus curveA
        bits point accumulator index current established.1 observed free
    refine ⟨(congrArg CShape.Value.toNat (retained (Add.Native.classifierRead modulus)
      (accumulator_not_modulus accumulator modulus))).trans established.1,
      (retained curveA aFree).trans established.2.1,
      (retained bits bitsFree).trans established.2.2.1,
      (retained point pointFree).trans established.2.2.2.1, ?_⟩
    have currentPoint : PointRepresents curve (current.1.read point) input.point := by
      rw [established.2.2.2.1]
      exact pointRep
    have currentBit : (current.1.read (.vectorGet bits index)).toBool =
        ClassicalAlgorithms.EllipticCurve.ScalarMul.scalarBit input.scalar index := by
      change ((current.1.read bits).get index).toBool = _
      rw [established.2.2.1]
      exact scalarRep index
    have pointStep := scalarSlotStep_represents_msbStep (environment := environment)
      curve modulus curveA bits point accumulator index current input.point _ _
      established.1 established.2.1 aFree bitsFree pointFree currentPoint
      established.2.2.2.2 currentBit
    rw [ClassicalAlgorithms.EllipticCurve.ScalarMul.msbStep_partialEval] at pointStep
    exact pointStep
  let initialized := ((Add.Native.infinityStep (environment := environment) accumulator
    entry.1).1, entry.2)
  have initial : Invariant 0 initialized := by
    refine ⟨(congrArg CShape.Value.toNat (Add.Native.infinityInto_preserves_read accumulator
      entry.1 (Add.Native.classifierRead modulus)
      (accumulator_not_modulus accumulator modulus))).trans actualModulus,
      (Add.Native.infinityInto_preserves_read accumulator entry.1 curveA aFree).trans actualA,
      Add.Native.infinityInto_preserves_read accumulator entry.1 bits bitsFree,
      Add.Native.infinityInto_preserves_read accumulator entry.1 point pointFree, ?_⟩
    rw [ClassicalAlgorithms.EllipticCurve.ScalarMul.partialEval_zero]
    exact Add.Native.infinityInto_represents curve accumulator entry.1
  have completed := Circuit.forRangeRecord_invariant scalarWidth
    (scalarSlot modulus curveA bits point accumulator)
    (scalarSlotStep (environment := environment) curve.field modulus curveA bits point accumulator)
    Invariant advance initialized initial
  have finalPoint := completed.2.2.2.2
  rw [ClassicalAlgorithms.EllipticCurve.ScalarMul.partialEval_final] at finalPoint
  exact finalPoint

/-- The entire returned store is precisely one canonical scalar-multiple write. -/
lemma scalarStep_store_solution (curve : CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState)
    (input : ClassicalAlgorithms.EllipticCurve.ScalarMul.Input curve scalarWidth)
    (actualModulus : (entry.1.read (Add.Native.classifierRead modulus)).toNat = curve.field.modulus)
    (actualA : entry.1.read curveA = Add.Native.doublingCurveAWord curve)
    (aFree : accumulator.key ∉ curveA.storageKeys)
    (bitsFree : accumulator.key ∉ bits.storageKeys)
    (pointFree : accumulator.key ∉ point.storageKeys)
    (scalarRep : ∀ index, (entry.1.read (.vectorGet bits index)).toBool =
      ClassicalAlgorithms.EllipticCurve.ScalarMul.scalarBit input.scalar index)
    (pointRep : PointRepresents curve (entry.1.read point) input.point) :
    (scalarStep (environment := environment) curve.field modulus curveA bits point
      accumulator entry).1.1 =
      entry.1.write accumulator (encodePoint curve (input.scalar.val • input.point)) := by
  have represented := scalarStep_represents_eval (environment := environment) curve modulus
    curveA bits point accumulator entry input actualModulus actualA aFree bitsFree pointFree
    scalarRep pointRep
  have encoded := ClassicalAlgorithms.EllipticCurve.encode_eq_of_decode_eq_some
    curve _ _ represented
  have outputEq := (encodeCode_decodeCode _).symm.trans (congrArg encodeCode encoded.symm)
  apply Store.store_eq_write_of_read_frame entry.1 _ accumulator _ outputEq
  intro shape other separate
  exact scalarStep_preserves_read curve.field modulus curveA bits point accumulator entry
    actualModulus (.storage other)
    (by simpa only [CInputRef.storageKeys, List.mem_singleton] using separate)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
