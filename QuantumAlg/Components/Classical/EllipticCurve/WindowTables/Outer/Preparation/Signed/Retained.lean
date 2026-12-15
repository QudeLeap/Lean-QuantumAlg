/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Stored
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame.Retained
import all QuantumAlg.Core.Execution.Classical.Retained.Composition

/-!
# Retained table allocation followed by paid stored-parameter preparation

The same ten actual retained cells receive the copied modulus and coefficient
before signed-row arithmetic. Borrowed point reads come from the original
Store; initialization and non-aliasing follow from these real allocations.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The frame consists precisely of the ten newly retained typed references. -/
def retainedFrame {kind : ProblemKind} (ctx : RuntimeCtx kind) (width baseCount : Nat) :
    Frame (RetainedCells.context ctx (sharedShapes width (2 * (baseCount + 1))))
      width (2 * (baseCount + 1)) :=
  Frame.ofRetainedCells
    (RetainedCells.references ctx (sharedShapes width (2 * (baseCount + 1))))
    (RetainedCells.references_keys_nodup ctx (sharedShapes width (2 * (baseCount + 1))))

/-- Allocate the real table cells, then copy caller p/a and execute the signed scope. -/
def retainPrepareFrom {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (baseCount : Nat)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) :
    Circuit model ctx
      (RetainedCells.context ctx (sharedShapes width (2 * (baseCount + 1)))) :=
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let lift := RetainedCells.transport ctx shapes
  (RetainedCells.allocate ctx shapes).seq
    (prepareFrom (retainedFrame ctx width baseCount) spec
      (lift.liftInput modulus) (lift.liftInput coefficient)
      (lift.liftInput base) (lift.liftInput target))

/-- The two constant operands have the initial numeric value in the same complete Store. -/
private def FrameZeroOne {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width rowCount : Nat} (frame : Frame ctx width rowCount) (store : Store ctx) : Prop :=
  (store.read (.storage frame.zero.toCStorageRef)).toNat = 0 ∧
    (store.read (.storage frame.one.toCStorageRef)).toNat = 0

/-- Canonical retained-cell initialization gives both constant operand reads. -/
private lemma frameZeroOne_ofRetainedCells {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width rowCount : Nat}
    (cells : RetainedCells.Cells ctx (sharedShapes width rowCount))
    (unique : cells.keys.Nodup) (store : Store ctx) (initial : cells.Initialized store) :
    FrameZeroOne (Frame.ofRetainedCells cells unique) store := by
  exact Frame.ofRetainedCells_zero_one_initial_nat cells unique store initial

/-- Any exact Store transport supplies the same original inputs to a recorded table tail. -/
private lemma retained_tail_post {model : ExecutionModel}
    {ctx after : RuntimeCtx model.kind} {width : Nat} (baseCount : Nat) (curve : CurveSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width))
    (first second : QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.AffinePoint curve.curve)
    (frame : Frame after width (2 * (baseCount + 1))) (lift : Transport ctx after)
    (push : Store ctx → Store after)
    (reads : ∀ before {shape : CShape} (input : CInputRef ctx shape),
      (push before).read (lift.liftInput input) = before.read input)
    (initialized : ∀ before, FrameZeroOne frame (push before)) :
    ∀ {Path : Type}
      (tail : Store after × model.HiddenState → (Store after × model.HiddenState) × Path),
      (∀ incoming : Store after × model.HiddenState,
        incoming.1.read (lift.liftInput modulus) =
          .unsignedWord curve.field.extendedWord →
        ((incoming.1.read (lift.liftInput coefficient)).toNat : ZMod curve.field.modulus) =
          curve.curve.a →
        PointRepresents curve (incoming.1.read (lift.liftInput base)) first.toMathlib →
        PointRepresents curve (incoming.1.read (lift.liftInput target)) second.toMathlib →
        (incoming.1.read (.storage frame.zero.toCStorageRef)).toNat = 0 →
        (incoming.1.read (.storage frame.one.toCStorageRef)).toNat = 0 →
        Constants frame curve (tail incoming).1.1 ∧
          pairedRows curve frame first second (tail incoming).1.1 ∧
          (tail incoming).1.1.read (lift.liftInput base) =
            incoming.1.read (lift.liftInput base) ∧
          (tail incoming).1.1.read (lift.liftInput target) =
            incoming.1.read (lift.liftInput target)) →
      ∀ before : Store ctx × model.HiddenState,
        before.1.read modulus = .unsignedWord curve.field.extendedWord →
        ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        let result := tail (push before.1, before.2)
        Constants frame curve result.1.1 ∧ pairedRows curve frame first second result.1.1 ∧
          result.1.1.read (lift.liftInput base) = before.1.read base ∧
          result.1.1.read (lift.liftInput target) = before.1.read target := by
  intro Path tail correct before pValue aValue baseRep targetRep
  have read {shape : CShape} (input : CInputRef ctx shape) :
      (push before.1).read (lift.liftInput input) = before.1.read input := reads before.1 input
  have initial := initialized before.1
  have result := correct (push before.1, before.2)
    ((read modulus).trans pValue)
    (by rw [read coefficient]; exact aValue)
    (by rw [read base]; exact baseRep)
    (by rw [read target]; exact targetRep) initial.1 initial.2
  exact ⟨result.1, result.2.1,
    result.2.2.1.trans (read base), result.2.2.2.trans (read target)⟩

/-- The actual retained allocator initializes the frame's zero and one cells. -/
private lemma retainedFrame_initial {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (width baseCount : Nat) (store : Store ctx) :
    FrameZeroOne (retainedFrame ctx width baseCount)
      (RetainedCells.pushStore ctx (sharedShapes width (2 * (baseCount + 1))) store) := by
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let after : RuntimeCtx kind := RetainedCells.context ctx shapes
  let cells : RetainedCells.Cells after shapes := RetainedCells.references ctx shapes
  let unique : cells.keys.Nodup := RetainedCells.references_keys_nodup ctx shapes
  let pushed : Store after := RetainedCells.pushStore ctx shapes store
  have initial : cells.Initialized pushed := RetainedCells.pushStore_initialized ctx shapes store
  exact frameZeroOne_ofRetainedCells
    (ctx := after) (width := width) (rowCount := 2 * (baseCount + 1))
    cells unique pushed initial

/-- A symbolic classical tail composes with allocation without expanding its path type. -/
private lemma retained_record_post {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (shapes : List CShape)
    (tailCode : Circuit model (RetainedCells.context ctx shapes)
      (RetainedCells.context ctx shapes)) (environment : model.Environment)
    (post : Store ctx × model.HiddenState →
      Store (RetainedCells.context ctx shapes) × model.HiddenState → Prop)
    (tail : Store (RetainedCells.context ctx shapes) × model.HiddenState →
      (Store (RetainedCells.context ctx shapes) × model.HiddenState) × tailCode.Path)
    (equation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State (RetainedCells.context ctx shapes) Reference (model.HiddenState × History)),
      tailCode.execute environment Reference state = state.mapClassical (fun entry =>
        let result := tail (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))))
    (correct : ∀ before, post before
      (tail (RetainedCells.pushStore ctx shapes before.1, before.2)).1) :
    ∃ step : Store ctx × model.HiddenState →
        (Store (RetainedCells.context ctx shapes) × model.HiddenState) ×
          ((RetainedCells.allocate (model := model) ctx shapes).seq tailCode).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        ((RetainedCells.allocate (model := model) ctx shapes).seq tailCode).execute
          environment Reference state =
          Eq.mp
            (congrArg
              (fun register : Register =>
                ExecutionState
                  (Store (RetainedCells.context ctx shapes) ×
                    (model.HiddenState ×
                      (History ×
                        ((RetainedCells.allocate (model := model) ctx shapes).seq tailCode).Path)))
                  (Register.prod register Reference))
              (RetainedCells.context_register ctx shapes).symm)
            (state.mapClassical (fun entry =>
              let result := step (entry.1, entry.2.1)
              (result.1.1, (result.1.2, (entry.2.2, result.2)))))) ∧
      ∀ before, post before (step before).1 := by
  let step := fun before : Store ctx × model.HiddenState =>
    let result := tail (RetainedCells.pushStore ctx shapes before.1, before.2)
    (result.1, (RetainedCells.allocatePath (model := model) ctx shapes, result.2))
  refine ⟨step, ?_, ?_⟩
  · intro reference history _ state
    exact RetainedCells.allocate_seq_execute ctx shapes tailCode
      environment tail equation reference state
  · exact correct

/-- An arbitrary retained frame composes with its actual prepared tail before specialization. -/
private lemma retained_preparation_post {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (baseCount : Nat)
    (shapes : List CShape)
    (frame : Frame (RetainedCells.context ctx shapes) width (2 * (baseCount + 1)))
    (free : ∀ {shape : CShape} (input : CInputRef ctx shape) (index : Fin 10),
      frame.keyAt index ∉ ((RetainedCells.transport ctx shapes).liftInput input).storageKeys)
    (initialized : ∀ store, FrameZeroOne frame (RetainedCells.pushStore ctx shapes store))
    (curve : CurveSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (environment : model.Environment)
    (first second : QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.AffinePoint curve.curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (firstOrder : addOrderOf first.toMathlib = order)
    (secondOrder : addOrderOf second.toMathlib = order) (widthPositive : 0 < width) :
    let after := RetainedCells.context ctx shapes
    let lift := RetainedCells.transport ctx shapes
    let code := (RetainedCells.allocate (model := model) ctx shapes).seq
      (prepareFrom frame curve.field (lift.liftInput modulus) (lift.liftInput coefficient)
        (lift.liftInput base) (lift.liftInput target))
    ∃ step : Store ctx × model.HiddenState → (Store after × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state =
          Eq.mp
            (congrArg
              (fun register : Register =>
                ExecutionState
                  (Store after × (model.HiddenState × (History × code.Path)))
                  (Register.prod register Reference))
              (RetainedCells.context_register ctx shapes).symm)
            (state.mapClassical (fun entry =>
              let result := step (entry.1, entry.2.1)
              (result.1.1, (result.1.2, (entry.2.2, result.2)))))) ∧
      ∀ before, before.1.read modulus = .unsignedWord curve.field.extendedWord →
        ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read (lift.liftInput base) = before.1.read base ∧
          (step before).1.1.read (lift.liftInput target) = before.1.read target := by
  let lift := RetainedCells.transport ctx shapes
  obtain ⟨tail, equation, correct⟩ := prepareFrom_actualRecord_post (model := model)
    frame curve (lift.liftInput modulus) (lift.liftInput coefficient)
    (lift.liftInput base) (lift.liftInput target) environment first second
    order prime large firstOrder secondOrder widthPositive (free coefficient 4)
    (free base) (free target)
  refine retained_record_post ctx shapes
    (prepareFrom frame curve.field (lift.liftInput modulus)
      (lift.liftInput coefficient) (lift.liftInput base) (lift.liftInput target))
    environment
    (fun before result =>
      before.1.read modulus = .unsignedWord curve.field.extendedWord →
      ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
      PointRepresents curve (before.1.read base) first.toMathlib →
      PointRepresents curve (before.1.read target) second.toMathlib →
      Constants frame curve result.1 ∧ pairedRows curve frame first second result.1 ∧
        result.1.read (lift.liftInput base) = before.1.read base ∧
        result.1.read (lift.liftInput target) = before.1.read target)
    tail equation ?_
  exact retained_tail_post (model := model) (ctx := ctx)
    (after := RetainedCells.context ctx shapes) (width := width)
    baseCount curve modulus coefficient base target first second frame lift
    (RetainedCells.pushStore ctx shapes)
    (@RetainedCells.pushStore_read_liftInput model.kind ctx shapes)
    initialized tail correct

/-- The complete actual record uses allocated cells, not caller initialization certificates. -/
lemma retainPrepareFrom_actualRecord_post {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (baseCount : Nat)
    (curve : CurveSpec width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (environment : model.Environment)
    (first second : QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.AffinePoint curve.curve)
    (order : Nat) (prime : order.Prime) (large : 3 < order)
    (firstOrder : addOrderOf first.toMathlib = order)
    (secondOrder : addOrderOf second.toMathlib = order) (widthPositive : 0 < width) :
    let shapes := sharedShapes width (2 * (baseCount + 1))
    let after := RetainedCells.context ctx shapes
    let lift := RetainedCells.transport ctx shapes
    let frame := retainedFrame ctx width baseCount
    let code := retainPrepareFrom (model := model) baseCount curve.field
      modulus coefficient base target
    ∃ step : Store ctx × model.HiddenState → (Store after × model.HiddenState) × code.Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        code.execute environment Reference state =
          Eq.mp
            (congrArg
              (fun register : Register =>
                ExecutionState
                  (Store after × (model.HiddenState × (History × code.Path)))
                  (Register.prod register Reference))
              (RetainedCells.context_register ctx shapes).symm)
            (state.mapClassical (fun entry =>
              let result := step (entry.1, entry.2.1)
              (result.1.1, (result.1.2, (entry.2.2, result.2)))))) ∧
      ∀ before, before.1.read modulus = .unsignedWord curve.field.extendedWord →
        ((before.1.read coefficient).toNat : ZMod curve.field.modulus) = curve.curve.a →
        PointRepresents curve (before.1.read base) first.toMathlib →
        PointRepresents curve (before.1.read target) second.toMathlib →
        Constants frame curve (step before).1.1 ∧
          pairedRows curve frame first second (step before).1.1 ∧
          (step before).1.1.read (lift.liftInput base) = before.1.read base ∧
          (step before).1.1.read (lift.liftInput target) = before.1.read target := by
  exact retained_preparation_post baseCount (sharedShapes width (2 * (baseCount + 1)))
    (retainedFrame ctx width baseCount)
    (fun input index =>
      Frame.retained_key_avoids_original ctx width (rowCount := 2 * (baseCount + 1)) input index)
    (@retainedFrame_initial model.kind ctx width baseCount)
    curve modulus coefficient base target environment first second order prime large
    firstOrder secondOrder widthPositive

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed
