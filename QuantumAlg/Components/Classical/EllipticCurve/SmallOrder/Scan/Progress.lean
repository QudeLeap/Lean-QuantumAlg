/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Advance
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Separation
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Read

/-!
# Actual comparison and point progress in an allocated scan round

An unmatched round compares its current point, advances the same accumulator,
and increments the same scalar cursor. The three allocated destinations are
separate from every transported caller read. A match instead retains the
comparison's returned Store and leaves the cursor unchanged.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

omit [BitWord.Selected model] in
private lemma shape_keys_ne {leftShape rightShape : CShape}
    (left : CWriteRef ctx leftShape) (right : CWriteRef ctx rightShape)
    (different : leftShape ≠ rightShape) : left.key ≠ right.key := by
  intro same
  exact different (CStorageRef.storageRef_shape_eq_of_key left.toCStorageRef
    right.toCStorageRef same)

/-- An unlatched round uses the actual comparison record without changing its input. -/
lemma roundRecord_search (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (notFound : before.1.read (read scratch.found) = .bit false) :
    (roundRecord (environment := environment) spec modulus curveA generator target scratch
      before).1 =
      (searchRecord (environment := environment) spec modulus curveA generator target scratch
        before).1 := by
  simp only [roundRecord, notFound, CShape.Value.toBool, Circuit.conditionalClassicalStep]

/-- A negative actual comparison advances precisely its returned Store and service state. -/
lemma searchRecord_unmatched (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (unmatched : (PointEquality.Native.compareStep (environment := environment)
      (read scratch.current) target scratch.found before.1).1.read (read scratch.found) =
        .bit false) :
    (searchRecord (environment := environment) spec modulus curveA generator target scratch
      before).1 =
      (advanceRecord (environment := environment) spec modulus curveA generator scratch
        ((PointEquality.Native.compareStep (environment := environment)
          (read scratch.current) target scratch.found before.1).1, before.2)).1 := by
  simp only [searchRecord, Circuit.sequenceRecord, Circuit.preserveHiddenRecord, selectRecord,
    unmatched, CShape.Value.toBool, Circuit.conditionalClassicalStep]

/-- Distinct represented points cause the real comparator to write a false match latch. -/
lemma compareStep_false_of_ne (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (current target : CInputRef ctx (PointShape width)) (found : CWriteRef ctx .bit)
    (store : Store ctx) (point goal : ClassicalAlgorithms.EllipticCurve.Point curve)
    (currentPoint : PointRepresents curve (store.read current) point)
    (targetPoint : PointRepresents curve (store.read target) goal) (different : point ≠ goal) :
    (PointEquality.Native.compareStep (environment := environment) current target found
      store).1.read (read found) = .bit false := by
  have rejected := (PointEquality.Native.compareInto_accepts_iff (environment := environment)
    curve current target found store point goal currentPoint targetPoint).not.mpr different
  rw [PointEquality.Native.compareInto_read_output] at rejected
  refine (PointEquality.Native.compareInto_read_output current target found store).trans ?_
  cases equal : PointEquality.pointEqual (store.read current) (store.read target) <;> simp_all

/-- A matched round writes only its latch and preserves the complete scalar cursor. -/
lemma roundRecord_matched_store (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (notFound : before.1.read (read scratch.found) = .bit false)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (currentPoint : PointRepresents curve (before.1.read (read scratch.current)) point)
    (targetPoint : PointRepresents curve (before.1.read target) point) :
    (roundRecord (environment := environment) curve.field modulus curveA generator target scratch
      before).1 = (before.1.write scratch.found (.bit true), before.2) := by
  have matched := (PointEquality.Native.compareInto_accepts_iff (environment := environment)
    curve (read scratch.current) target scratch.found before.1 point point
    currentPoint targetPoint).mpr rfl
  rw [roundRecord_search curve.field modulus curveA generator target scratch before notFound,
    searchRecord_matched curve.field modulus curveA generator target scratch before matched]
  have bitTrue : PointEquality.pointEqual (before.1.read (read scratch.current))
      (before.1.read target) = true := by
    rw [PointEquality.Native.compareInto_read_output] at matched
    exact CShape.Value.bit.inj matched
  rw [PointEquality.Native.compareStep_store, bitTrue]

omit [BitWord.Selected model] in
/-- All three actual scan destinations avoid every transported caller input. -/
lemma scratchOfCells_separated {outer : RuntimeCtx model.kind}
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) {shape : CShape}
    (input : CInputRef outer shape) :
    (scratchOfCells cells).current.key ∉ (transport.liftInput input).storageKeys ∧
      (scratchOfCells cells).counter.key ∉ (transport.liftInput input).storageKeys ∧
      (scratchOfCells cells).found.key ∉ (transport.liftInput input).storageKeys := by
  cases cells with
  | cons current tail =>
      cases tail with
      | cons counter tail =>
          cases tail with
          | cons found tail => exact ⟨separated.1 input, separated.2.1 input,
              separated.2.2.1 input⟩

/-- An actual unmatched round advances the represented point and preserves all caller reads. -/
lemma roundRecord_progress {outer : RuntimeCtx model.kind}
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef outer (.unsignedWord (width + 1)))
    (curveA : CInputRef outer (.unsignedWord width))
    (generator target : CInputRef outer (PointShape width))
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport)
    (source : Store outer) (before : Store ctx × model.HiddenState)
    (reads : transport.ReadsAs source before.1)
    (actualModulus : (source.read (read modulus)).toNat = curve.field.modulus)
    (actualA : source.read curveA = Add.Native.doublingCurveAWord curve)
    (point generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve)
    (currentPoint : PointRepresents curve
      (before.1.read (read (scratchOfCells cells).current)) point)
    (actualGenerator : PointRepresents curve (source.read generator) generatorPoint)
    (actualTarget : PointRepresents curve (source.read target) goal)
    (different : point ≠ goal)
    (notFound : before.1.read (read (scratchOfCells cells).found) = .bit false) :
    let after := (roundRecord (environment := environment) curve.field
      (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput generator)
      (transport.liftInput target) (scratchOfCells cells) before).1
    transport.ReadsAs source after.1 ∧
      after.1.read (read (scratchOfCells cells).found) = .bit false ∧
      after.1.read (read (scratchOfCells cells).counter) = CShape.wordOfNat capacity
        ((before.1.read (read (scratchOfCells cells).counter)).toNat + 1) ∧
      PointRepresents curve (after.1.read (read (scratchOfCells cells).current))
        (point + generatorPoint) := by
  let scratch := scratchOfCells cells
  let compared := (PointEquality.Native.compareStep (environment := environment)
    (read scratch.current) (transport.liftInput target) scratch.found before.1).1
  have falseBit : compared.read (read scratch.found) = .bit false :=
    compareStep_false_of_ne curve (read scratch.current) (transport.liftInput target)
      scratch.found before.1 point goal currentPoint (by
        rw [reads target]
        exact actualTarget) different
  have comparedReads : transport.ReadsAs source compared := by
    intro shape input
    exact (PointEquality.Native.compareInto_preserves_read (read scratch.current)
      (transport.liftInput target) scratch.found before.1 (transport.liftInput input)
      (scratchOfCells_separated cells transport separated input).2.2).trans (reads input)
  have comparedModulus : (compared.read (read (transport.liftWrite modulus))).toNat =
      curve.field.modulus := by
    rw [show read (transport.liftWrite modulus) = transport.liftInput (read modulus) from
      (transport.liftWrite_input modulus).symm, comparedReads]
    exact actualModulus
  have comparedA : compared.read (transport.liftInput curveA) =
      Add.Native.doublingCurveAWord curve := (comparedReads curveA).trans actualA
  have pointRead : compared.read (read scratch.current) = before.1.read (read scratch.current) := by
    dsimp only [compared]
    rw [PointEquality.Native.compareStep_store]
    exact Store.read_write_other _ scratch.found scratch.current.toCStorageRef _
      (shape_keys_ne scratch.found scratch.current (by intro same; cases same))
  have counterRead : compared.read (read scratch.counter) =
      before.1.read (read scratch.counter) := by
    dsimp only [compared]
    rw [PointEquality.Native.compareStep_store]
    exact Store.read_write_other _ scratch.found scratch.counter.toCStorageRef _
      (shape_keys_ne scratch.found scratch.counter (by intro same; cases same))
  dsimp only
  rw [roundRecord_search _ _ _ _ _ _ _ notFound,
    searchRecord_unmatched _ _ _ _ _ _ _ falseBit]
  change transport.ReadsAs source (advanceRecord (environment := environment) curve.field
      (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput generator)
      scratch (compared, before.2)).1.1 ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro shape input
    exact (advanceRecord_read_other curve (transport.liftWrite modulus)
      (transport.liftInput curveA) (transport.liftInput generator) scratch (compared, before.2)
      comparedModulus comparedA (transport.liftInput input)
      (scratchOfCells_separated cells transport separated input).1
      (scratchOfCells_separated cells transport separated input).2.1).trans (comparedReads input)
  · rw [advanceRecord_store curve _ _ _ scratch (compared, before.2) comparedModulus comparedA]
    exact (Store.read_write_other _ scratch.counter scratch.found.toCStorageRef _
      (shape_keys_ne scratch.counter scratch.found (by intro same; cases same))).trans
      ((Store.read_write_other _ scratch.current scratch.found.toCStorageRef _
        (shape_keys_ne scratch.current scratch.found (by intro same; cases same))).trans falseBit)
  · exact (advanceRecord_counter curve _ _ _ scratch (compared, before.2)
      comparedModulus comparedA).trans
      (congrArg (fun value : CShape.Value (.unsignedWord capacity) =>
        CShape.wordOfNat capacity (value.toNat + 1)) counterRead)
  · exact advanceRecord_point curve _ _ _ scratch (compared, before.2) comparedModulus comparedA
      point generatorPoint (by simpa only [pointRead] using currentPoint)
      (by
        rw [comparedReads generator]
        exact actualGenerator)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
