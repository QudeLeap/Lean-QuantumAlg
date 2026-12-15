/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Retained
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained.Frame

/-!
# Actual sampled offset followed by original-point table preparation

The real sampled raw point remains in its original retained cell. Paid table
preparation reads the original p,a,G,Q inputs and adds its own fresh tables.
The offset is neither substituted for Q nor sampled again. Only public
capacities and structural input references construct the complete sequence.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width capacity : Nat}

/-- Original caller reads retain their structural identity under actual offset allocation. -/
def afterOffset {shape : CShape} (input : CInputRef ctx shape) :
    CInputRef (resultCtx ctx width) shape :=
  input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
    ctx.canonicalFreshKey_fresh

/-- Actual original-point tables follow the same actual retained raw offset. -/
def post (ctx : RuntimeCtx kind) (width baseCount : Nat) : RuntimeCtx kind :=
  RetainedCells.context (resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))

/-- The original raw point reference survives the subsequent table allocations. -/
def offsetRead (ctx : RuntimeCtx kind) (width baseCount : Nat) :
    CInputRef (post ctx width baseCount) (PointEquality.RawPointShape width) :=
  (RetainedCells.transport (resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).liftInput
      (.storage (resultRef ctx width).toCStorageRef)

/-- Every original caller reference survives both concrete retained allocation stages. -/
def originalInput (baseCount : Nat) {shape : CShape} (input : CInputRef ctx shape) :
    CInputRef (post ctx width baseCount) shape :=
  (RetainedCells.transport (resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).liftInput
      (afterOffset input)

/-- Both arrays belong to precisely the table cells allocated after the original raw offset. -/
def tableFrame (ctx : RuntimeCtx kind) (width baseCount : Nat) :
    WindowTables.Outer.Frame (post ctx width baseCount) width (2 * (baseCount + 1)) :=
  WindowTables.Outer.Preparation.Signed.retainedFrame (resultCtx ctx width) width baseCount

/-- The complete quantum carrier is unchanged by both real classical allocation stages. -/
lemma post_register (ctx : RuntimeCtx kind) (width baseCount : Nat) :
    (post ctx width baseCount).register = ctx.register :=
  RetainedCells.context_register (resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- Paid original-input table preparation consumes the actual offset stage's returned Store. -/
def tables (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Circuit model (resultCtx ctx width) (post ctx width baseCount) :=
  WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom baseCount
    (afterOffset (EllipticCurve.Input.modulusRef input))
    (afterOffset (EllipticCurve.Input.coefficientARef input))
    (afterOffset (EllipticCurve.Input.generatorRef input))
    (afterOffset (EllipticCurve.Input.targetRef input))

/-- One actual sample, its paid scalar multiplication and the original G/Q tables run in order. -/
def code (baseCount : Nat) (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Circuit model ctx (post ctx width baseCount) :=
  .seq (retained input) (tables baseCount input)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
