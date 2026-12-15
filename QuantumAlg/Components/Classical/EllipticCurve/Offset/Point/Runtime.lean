/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Model

/-!
# Paid offset-point preparation from the original runtime input

One actual random-bit sampler writes a private scalar. The supplied-input scalar
program then reads that cell and the original p, a and G to produce a private
nominal point. A final paid unpack writes its flag and coordinates to the caller.
Both private cells are released. Only public widths and actual storage references
construct this program; input validity and elliptic-curve witnesses are proof data.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width capacity : Nat}

/-- The sampled scalar and resulting nominal point are actual private cells. -/
def shapes (width capacity : Nat) : List CShape :=
  [.unsignedWord capacity, PointShape width]

/-- The sample is kept in the first real lexical cell throughout scalar multiplication. -/
def scalarCell (cells : Cells ctx (shapes width capacity)) :
    CWriteRef ctx (.unsignedWord capacity) :=
  (cellAt cells ⟨0, by change 0 < 2; decide⟩).ref

/-- The computed nominal point occupies a separate actual lexical destination. -/
def pointCell (cells : Cells ctx (shapes width capacity)) : CWriteRef ctx (PointShape width) :=
  (cellAt cells ⟨1, by change 1 < 2; decide⟩).ref

/-- The final coordinates are exposed by an existing paid native unpack instruction. -/
def finishOp (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) :
    ClassicalOp (PointShape width) (PointEquality.RawPointShape width) ctx ctx :=
  .unpackEllipticCurvePoint width ctx (Add.Native.classifierRead (pointCell cells)) output

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

/-- The same supplied-input scalar routine consumes the actual sampled scalar cell. -/
def multiply (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity)) : Circuit model ctx ctx :=
  ScalarMul.Native.Runtime.Input.into input (Add.Native.classifierRead (scalarCell cells))
    (pointCell cells)

/-- Sampling, scalar multiplication and unpacking are all charged actual execution stages. -/
def body (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) : Circuit model ctx ctx :=
  .seq (OffsetSampler.Native.into (EllipticCurve.Input.orderRef input) (scalarCell cells))
    (.seq (multiply input cells) (BitWord.instruction (execution := model) (finishOp cells output)))

/-- Private scalar and point storage is allocated and released around the actual preparation. -/
def into (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) : Circuit model ctx ctx :=
  withCells ctx (shapes width capacity) fun cells _ transport _ =>
    body (transport.liftInput input) cells (transport.liftWrite output)

/-- Fresh raw output keeps the complete original input record live and separate. -/
abbrev resultCtx (ctx : RuntimeCtx kind) (width : Nat) : RuntimeCtx kind :=
  ctx.addRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
    ctx.canonicalFreshKey_fresh

/-- The result is the newly allocated actual raw point cell. -/
def resultRef (ctx : RuntimeCtx kind) (width : Nat) :
    CWriteRef (resultCtx ctx width) (PointEquality.RawPointShape width) :=
  CWriteRef.retainedHead ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
    ctx.canonicalFreshKey_fresh

/-- Retained preparation derives input separation from real fresh result allocation. -/
def retained (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    Circuit model ctx (resultCtx ctx width) :=
  .seq (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh)
    (into (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
