/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation

/-!
# Paid small-order decision followed by actual large-order preparation

Both stored arms have one fixed output context. The small arm only allocates
empty classical offset/table cells and preserves its already computed scalar.
The large arm executes the actual sampler, scalar multiplication and original
G/negative-Q tables. All operands come from the same original raw input.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

/-- With Fourier width s+4, this is one less than the number of 16-bit windows. -/
def windowBaseCount (capacity : Nat) : Nat := (capacity + 3) / 16

/-- Both fixed arms return the same actual raw offset and table allocations. -/
def post {kind : ProblemKind} (ctx : RuntimeCtx kind) (width capacity baseCount : Nat) :
    RuntimeCtx kind :=
  OffsetPoint.Runtime.Preparation.post (Prefix.post ctx capacity) width baseCount

/-- The same original caller read survives the prefix and the selected preparation arm. -/
def originalInput {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {width capacity : Nat} (baseCount : Nat) {shape : CShape} (input : CInputRef ctx shape) :
    CInputRef (post ctx width capacity baseCount) shape :=
  OffsetPoint.Runtime.Preparation.originalInput baseCount (Prefix.liftInput capacity input)

/-- The optional scalar is the actual result returned by the paid small-order scan. -/
def resultRead {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (width capacity baseCount : Nat) :
    CInputRef (post ctx width capacity baseCount) (Prefix.outputShape capacity) :=
  OffsetPoint.Runtime.Preparation.originalInput baseCount
    (.storage (Prefix.resultRef ctx capacity).toCStorageRef)

/-- The paid decision remains readable in the complete returned context. -/
def flagRead {kind : ProblemKind} (ctx : RuntimeCtx kind) (width capacity baseCount : Nat) :
    CInputRef (post ctx width capacity baseCount) .bit :=
  OffsetPoint.Runtime.Preparation.originalInput baseCount
    (Cutoff.flagRead (Prefix.flagRef ctx capacity))

/-- This reference identifies the actual large arm's single sampled raw point. -/
def offsetRead {kind : ProblemKind} (ctx : RuntimeCtx kind) (width capacity baseCount : Nat) :
    CInputRef (post ctx width capacity baseCount) (PointEquality.RawPointShape width) :=
  OffsetPoint.Runtime.Preparation.offsetRead (Prefix.post ctx capacity) width baseCount

/-- This frame names precisely the actual tables returned by the selected arm. -/
def tableFrame {kind : ProblemKind} (ctx : RuntimeCtx kind) (width capacity baseCount : Nat) :
    WindowTables.Outer.Frame (post ctx width capacity baseCount) width (2 * (baseCount + 1)) :=
  OffsetPoint.Runtime.Preparation.tableFrame (Prefix.post ctx capacity) width baseCount

/-- No preparation arm changes the original complete quantum carrier. -/
lemma post_register {kind : ProblemKind} (ctx : RuntimeCtx kind)
    (width capacity baseCount : Nat) :
    (post ctx width capacity baseCount).register = ctx.register :=
  (OffsetPoint.Runtime.Preparation.post_register (Prefix.post ctx capacity) width baseCount).trans
    (Prefix.post_register ctx capacity)

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The small arm allocates only the same empty classical result cells; it never samples. -/
def blank (ctx : RuntimeCtx model.kind) (width baseCount : Nat) :
    Circuit model ctx (OffsetPoint.Runtime.Preparation.post ctx width baseCount) :=
  .seq (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
    ctx.canonicalFreshKey_fresh)
    (RetainedCells.allocate (OffsetPoint.Runtime.resultCtx ctx width)
      (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))))

/-- The actual returned decision selects exactly two stored subtrees. -/
def selected (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) :
    Circuit model ctx (OffsetPoint.Runtime.Preparation.post ctx width baseCount) :=
  .ifBit flag (blank ctx width baseCount) (OffsetPoint.Runtime.Preparation.code baseCount input)

/-- Paid comparison and scan precede actual large-order preparation on the same returned Store. -/
def code (baseCount : Nat) (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Circuit model ctx (post ctx width capacity baseCount) :=
  .seq (Prefix.code input)
    (selected baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity)))

/-- The actual output exposes the original small result and every retained preparation cell. -/
def run (baseCount : Nat) (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    AlgorithmRun model ctx (post ctx width capacity baseCount) (Prefix.outputShape capacity) where
  code := code baseCount input
  output := Output.all (post ctx width capacity baseCount)
    (.read (resultRead ctx width capacity baseCount))

/-- Only public widths determine the canonical program and its original structural input. -/
def canonicalRun (width capacity : Nat) :
    AlgorithmRun model (EllipticCurve.Input.Context.pre model.kind width capacity)
      (post (EllipticCurve.Input.Context.pre model.kind width capacity)
        width capacity (windowBaseCount capacity)) (Prefix.outputShape capacity) :=
  run (windowBaseCount capacity) (EllipticCurve.Input.Context.reference model.kind width capacity)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
