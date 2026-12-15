/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Record
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Specialization
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Complete.Correctness

/-!
# Point and scalar values after an actual scan advance

Complete stored-parameter addition writes the accumulator in place. The
following fixed-width increment reads the same scalar cursor as before that
point write. The actual record retains its service state and both paths;
all caller reads outside these two destinations are unchanged.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

omit [BitWord.Selected model] in
private lemma point_word_distinct (point : CWriteRef ctx (PointShape width))
    (word : CWriteRef ctx (.unsignedWord capacity)) : point.key ≠ word.key := by
  intro same
  have shapes := CStorageRef.storageRef_shape_eq_of_key point.toCStorageRef word.toCStorageRef same
  cases shapes

/-- The full actual returned store performs the point write and then the scalar increment. -/
lemma advanceRecord_store (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (before : Store ctx × model.HiddenState)
    (actualModulus : (before.1.read (read modulus)).toNat = curve.field.modulus)
    (actualA : before.1.read curveA = Add.Native.doublingCurveAWord curve) :
    (advanceRecord (environment := environment) curve.field modulus curveA generator scratch
      before).1.1 =
      (before.1.write scratch.current
        (Add.Native.additionOutputValue curve (before.1.read (read scratch.current))
          (before.1.read generator))).write scratch.counter
            (CShape.wordOfNat capacity ((before.1.read (read scratch.counter)).toNat + 1)) := by
  change ((Add.Native.Runtime.addIntoStep (environment := environment) curve.field modulus curveA
    (read scratch.current) generator scratch.current before).1.1.applyOp
      (incrementOp scratch)) = _
  rw [Add.Native.Runtime.addIntoStep_store_original curve modulus curveA
    (read scratch.current) generator scratch.current before.1 before.2 actualModulus actualA]
  change (before.1.write scratch.current _).write scratch.counter
    (CShape.wordOfNat capacity (((before.1.write scratch.current _).read
      (.storage scratch.counter.toCStorageRef)).toNat + 1)) = _
  rw [Store.read_write_other _ scratch.current scratch.counter.toCStorageRef _
    (point_word_distinct scratch.current scratch.counter)]
  rfl

/-- The actual counter follows the native wrapping increment, including the terminal wrap. -/
lemma advanceRecord_counter (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (before : Store ctx × model.HiddenState)
    (actualModulus : (before.1.read (read modulus)).toNat = curve.field.modulus)
    (actualA : before.1.read curveA = Add.Native.doublingCurveAWord curve) :
    (advanceRecord (environment := environment) curve.field modulus curveA generator scratch
      before).1.1.read (read scratch.counter) =
        CShape.wordOfNat capacity ((before.1.read (read scratch.counter)).toNat + 1) := by
  rw [advanceRecord_store curve modulus curveA generator scratch before actualModulus actualA]
  exact Store.read_write_same _ scratch.counter _

/-- Complete point addition gives the next semantic point on the same in-place accumulator. -/
lemma advanceRecord_point (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (before : Store ctx × model.HiddenState)
    (actualModulus : (before.1.read (read modulus)).toNat = curve.field.modulus)
    (actualA : before.1.read curveA = Add.Native.doublingCurveAWord curve)
    (point generatorPoint : ClassicalAlgorithms.EllipticCurve.Point curve)
    (currentPoint : PointRepresents curve (before.1.read (read scratch.current)) point)
    (actualGenerator : PointRepresents curve (before.1.read generator) generatorPoint) :
    PointRepresents curve
      ((advanceRecord (environment := environment) curve.field modulus curveA generator scratch
        before).1.1.read (read scratch.current)) (point + generatorPoint) := by
  rw [advanceRecord_store curve modulus curveA generator scratch before actualModulus actualA]
  have retained := Store.read_write_other
    (before.1.write scratch.current (Add.Native.additionOutputValue curve
      (before.1.read (read scratch.current)) (before.1.read generator)))
    scratch.counter scratch.current.toCStorageRef
    (CShape.wordOfNat capacity ((before.1.read (read scratch.counter)).toNat + 1))
    (Ne.symm (point_word_distinct scratch.current scratch.counter))
  change PointRepresents curve
    (((before.1.write scratch.current (Add.Native.additionOutputValue curve
      (before.1.read (read scratch.current)) (before.1.read generator))).write scratch.counter
      (CShape.wordOfNat capacity ((before.1.read (read scratch.counter)).toNat + 1))).read
        (.storage scratch.current.toCStorageRef)) _
  rw [retained, Store.read_write_same]
  exact Add.Native.additionOutputValue_represents curve
    (before.1.read (read scratch.current)) (before.1.read generator) point generatorPoint
    currentPoint actualGenerator

/-- Every structural caller read outside the point and scalar destinations is preserved. -/
lemma advanceRecord_read_other (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (before : Store ctx × model.HiddenState)
    (actualModulus : (before.1.read (read modulus)).toNat = curve.field.modulus)
    (actualA : before.1.read curveA = Add.Native.doublingCurveAWord curve)
    {shape : CShape} (input : CInputRef ctx shape)
    (pointSeparate : scratch.current.key ∉ input.storageKeys)
    (counterSeparate : scratch.counter.key ∉ input.storageKeys) :
    (advanceRecord (environment := environment) curve.field modulus curveA generator scratch
      before).1.1.read input = before.1.read input := by
  rw [advanceRecord_store curve modulus curveA generator scratch before actualModulus actualA]
  exact (Store.read_write_of_not_mem_storageKeys _ scratch.counter _ input counterSeparate).trans
    (Store.read_write_of_not_mem_storageKeys before.1 scratch.current _ input pointSeparate)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
