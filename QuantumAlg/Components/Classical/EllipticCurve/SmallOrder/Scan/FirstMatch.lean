/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Progress
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Initialization

/-!
# First-match coverage of the actual bounded point scan

Before the first matching scalar, the real accumulator represents successive
natural multiples of the supplied generator. The matching round retains its
scalar cursor. Every remaining round fixes the entire returned Store and
persistent service state.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} {ctx outer : RuntimeCtx model.kind} {width capacity : Nat}

/-- The actual allocated cursor and all original caller readings before one comparison. -/
def CursorAt (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (source : Store outer) (generator : ClassicalAlgorithms.EllipticCurve.Point curve)
    (index : Nat) (state : Store ctx × model.HiddenState) : Prop :=
  transport.ReadsAs source state.1 ∧
    state.1.read (read (scratchOfCells cells).found) = .bit false ∧
    state.1.read (read (scratchOfCells cells).counter) = CShape.wordOfNat capacity index ∧
    PointRepresents curve (state.1.read (read (scratchOfCells cells).current)) (index • generator)

variable [BitWord.Selected model] {environment : model.Environment}

/-- Paid initialization establishes the actual zeroth multiple and preserves every caller read. -/
lemma initializationRecord_cursorAt (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) (source : Store outer)
    (before : Store ctx × model.HiddenState) (reads : transport.ReadsAs source before.1)
    (generator : ClassicalAlgorithms.EllipticCurve.Point curve) :
    CursorAt curve cells transport source generator 0
      ((initializationRecord (environment := environment) (scratchOfCells cells) before.1).1,
        before.2) := by
  refine ⟨?_, initializationRecord_found _ _, initializationRecord_counter _ _, ?_⟩
  · intro shape input
    rw [initializationRecord_store]
    rcases scratchOfCells_separated cells transport separated input with ⟨point, counter, flag⟩
    exact (Store.read_write_of_not_mem_storageKeys _ _ _ _ point).trans
      ((Store.read_write_of_not_mem_storageKeys _ _ _ _ flag).trans
        ((Store.read_write_of_not_mem_storageKeys _ _ _ _ counter).trans (reads input)))
  · simpa only [zero_nsmul] using initializationRecord_point curve (scratchOfCells cells) before.1

/-- The real unmatched round carries the scalar and point invariant to the next index. -/
lemma roundRecord_cursorAt (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef outer (.unsignedWord (width + 1)))
    (curveA : CInputRef outer (.unsignedWord width))
    (generator target : CInputRef outer (PointShape width))
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) (source : Store outer)
    (actualModulus : (source.read (read modulus)).toNat = curve.field.modulus)
    (actualA : source.read curveA = Add.Native.doublingCurveAWord curve)
    (generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve)
    (actualGenerator : PointRepresents curve (source.read generator) generatorPoint)
    (actualTarget : PointRepresents curve (source.read target) goal)
    (index : Nat) (fits : index < 2 ^ capacity)
    (before : Store ctx × model.HiddenState)
    (cursor : CursorAt curve cells transport source generatorPoint index before)
    (different : index • generatorPoint ≠ goal) :
    CursorAt curve cells transport source generatorPoint (index + 1)
      (roundRecord (environment := environment) curve.field (transport.liftWrite modulus)
        (transport.liftInput curveA) (transport.liftInput generator) (transport.liftInput target)
        (scratchOfCells cells) before).1 := by
  rcases cursor with ⟨reads, notFound, scalar, point⟩
  rcases roundRecord_progress curve modulus curveA generator target cells transport separated
    source before reads actualModulus actualA (index • generatorPoint) generatorPoint goal point
    actualGenerator actualTarget different notFound with ⟨retained, flag, nextScalar, nextPoint⟩
  refine ⟨retained, flag, ?_, ?_⟩
  · simpa only [scalar, CShape.wordOfNat_val, CShape.wordModulus, Nat.mod_eq_of_lt fits] using
      nextScalar
  · simpa only [add_nsmul, one_nsmul] using nextPoint

/-- After a first match, all remaining actual rounds fix the whole Store and service state. -/
lemma roundRecord_suffix_fixed (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (initial : Store ctx × model.HiddenState) (prefixLength total : Nat)
    (enough : prefixLength ≤ total)
    (found : ((fun state => (roundRecord (environment := environment) spec modulus curveA
      generator target scratch state).1)^[prefixLength] initial).1.read (read scratch.found) =
        .bit true) :
    (fun state => (roundRecord (environment := environment) spec modulus curveA generator target
      scratch state).1)^[total] initial =
      (fun state => (roundRecord (environment := environment) spec modulus curveA generator target
        scratch state).1)^[prefixLength] initial := by
  let step := fun state => (roundRecord (environment := environment) spec modulus curveA
    generator target scratch state).1
  change step^[total] initial = step^[prefixLength] initial
  calc
    step^[total] initial = step^[(total - prefixLength) + prefixLength] initial := by
      rw [Nat.sub_add_cancel enough]
    _ = step^[total - prefixLength] (step^[prefixLength] initial) :=
      Function.iterate_add_apply step _ _ initial
    _ = step^[prefixLength] initial :=
      roundRecord_iterate_found spec modulus curveA generator target scratch _ found _

/-- The actual bounded scan returns the first matching scalar without replacing any caller input. -/
lemma loop_firstMatch (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec width)
    (modulus : CWriteRef outer (.unsignedWord (width + 1)))
    (curveA : CInputRef outer (.unsignedWord width))
    (generator target : CInputRef outer (PointShape width))
    (cells : Cells ctx (scratchShapes width capacity)) (transport : Transport outer ctx)
    (separated : cells.TransportSeparated transport) (source : Store outer)
    (before : Store ctx × model.HiddenState) (reads : transport.ReadsAs source before.1)
    (actualModulus : (source.read (read modulus)).toNat = curve.field.modulus)
    (actualA : source.read curveA = Add.Native.doublingCurveAWord curve)
    (generatorPoint goal : ClassicalAlgorithms.EllipticCurve.Point curve)
    (actualGenerator : PointRepresents curve (source.read generator) generatorPoint)
    (actualTarget : PointRepresents curve (source.read target) goal)
    (first : Nat) (within : first < scanBound capacity)
    (pointMatch : first • generatorPoint = goal)
    (earlier : ∀ index < first, index • generatorPoint ≠ goal) :
    let initial := ((initializationRecord (environment := environment)
      (scratchOfCells cells) before.1).1, before.2)
    let step := fun state => (roundRecord (environment := environment) curve.field
      (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput generator)
      (transport.liftInput target) (scratchOfCells cells) state).1
    let after := step^[scanBound capacity] initial
    transport.ReadsAs source after.1 ∧
      after.1.read (read (scratchOfCells cells).found) = .bit true ∧
      after.1.read (read (scratchOfCells cells).counter) = CShape.wordOfNat capacity first := by
  let scratch := scratchOfCells cells
  let initial := ((initializationRecord (environment := environment) scratch before.1).1, before.2)
  let step := fun state => (roundRecord (environment := environment) curve.field
    (transport.liftWrite modulus) (transport.liftInput curveA) (transport.liftInput generator)
    (transport.liftInput target) scratch state).1
  have capacityBound : scanBound capacity ≤ 2 ^ capacity := Nat.min_le_right _ _
  have invariant : ∀ count, count ≤ first →
      CursorAt curve cells transport source generatorPoint count (step^[count] initial) := by
    intro count
    induction count with
    | zero =>
        intro _
        exact initializationRecord_cursorAt curve cells transport separated source before reads
          generatorPoint
    | succ count ih =>
        intro countBound
        rw [Function.iterate_succ_apply']
        exact roundRecord_cursorAt curve modulus curveA generator target cells transport separated
          source actualModulus actualA generatorPoint goal actualGenerator actualTarget count
          (lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_of_succ_le countBound)
            (Nat.le_of_lt within)) capacityBound)
          _ (ih (Nat.le_trans (Nat.le_succ count) countBound))
          (earlier count (Nat.lt_of_succ_le countBound))
  have cursor := invariant first (Nat.le_refl first)
  have finalStep : step (step^[first] initial) =
      ((step^[first] initial).1.write scratch.found (.bit true),
        (step^[first] initial).2) :=
    roundRecord_matched_store curve (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) scratch _ cursor.2.1 goal
      (by simpa only [pointMatch] using cursor.2.2.2)
      (by
        rw [cursor.1 target]
        exact actualTarget)
  have atMatch : (step^[first + 1] initial).1.read (read scratch.found) = .bit true := by
    rw [Function.iterate_succ_apply', finalStep]
    exact Store.read_write_same _ scratch.found _
  have stable : step^[scanBound capacity] initial = step^[first + 1] initial :=
    roundRecord_suffix_fixed curve.field (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) scratch initial (first + 1)
      (scanBound capacity) (Nat.succ_le_of_lt within) atMatch
  change transport.ReadsAs source (step^[scanBound capacity] initial).1 ∧ _
  rw [stable, Function.iterate_succ_apply', finalStep]
  refine ⟨?_, Store.read_write_same _ scratch.found _, ?_⟩
  · intro shape input
    exact (Store.read_write_of_not_mem_storageKeys _ scratch.found _ _
      (scratchOfCells_separated cells transport separated input).2.2).trans (cursor.1 input)
  · have different : scratch.found.key ≠ scratch.counter.key := by
      intro same
      have shapes := CStorageRef.storageRef_shape_eq_of_key scratch.found.toCStorageRef
        scratch.counter.toCStorageRef same
      cases shapes
    exact (Store.read_write_other _ scratch.found scratch.counter.toCStorageRef _ different).trans
      cursor.2.2.1

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
