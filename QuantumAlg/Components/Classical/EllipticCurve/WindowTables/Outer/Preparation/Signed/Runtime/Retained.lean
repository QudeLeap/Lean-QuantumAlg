/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Correctness
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Retained

/-!
# Fresh retained tables with actual runtime parameter preparation

The ten real retained cells supply their own initialization and every required
separation from the original caller. The code receives no modulus specification;
its theorem interprets the same returned finite tables using the original input
promise and preserves the complete reference state and chronological records.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.EllipticCurve

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- Allocate the real table cells, then copy caller p/a and execute the signed scope. -/
def retainPrepareFrom {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat} (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) :
    Circuit model ctx
      (RetainedCells.context ctx (sharedShapes width (2 * (baseCount + 1)))) :=
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let lift := RetainedCells.transport ctx shapes
  (RetainedCells.allocate ctx shapes).seq
    (prepareFrom (retainedFrame ctx width baseCount)
      (lift.liftInput modulus) (lift.liftInput coefficient)
      (lift.liftInput base) (lift.liftInput target))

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
      (prepareFrom frame (lift.liftInput modulus) (lift.liftInput coefficient)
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
    (prepareFrom frame (lift.liftInput modulus)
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
    let code := retainPrepareFrom (model := model) baseCount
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

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
