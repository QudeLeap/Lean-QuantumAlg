/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Space
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources

/-!
# Resources of actual sampled offset-point preparation

The native event pool and serial duration include the random sampler, complete
runtime scalar multiplication and final paid unpack. The sampled scalar and
computed point coexist throughout; the sampler and scalar scratch scopes are
reused sequentially. Every resident and auxiliary bound retains the caller.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution ClassicalWorkspace

noncomputable section

/-- One real unpack instruction exposes the computed nominal point. -/
def unpackEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.unpackEllipticCurvePoint width)))

/-- Every stage is charged through the existing independent native envelope of its code. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (width capacity : Nat) :
    ResourcePool model :=
  OffsetSampler.Native.envelope model capacity +
    (ScalarMul.Native.Runtime.Input.envelope model width capacity +
      ResourcePool.singleton (unpackEvent model width))

/-- Sequential sampler and scalar scopes reuse their temporary storage. -/
def bodyScratchSpace (kind : ProblemKind) (width capacity : Nat) : SpacePool kind :=
  SpacePool.max (OffsetSampler.Native.scratchSpace kind capacity)
    (ScalarMul.Native.Runtime.Input.scratchSpace kind width)

/-- Both allocated preparation cells coexist with the largest active arithmetic scope. -/
def scratchSpace (kind : ProblemKind) (width capacity : Nat) : SpacePool kind :=
  ((shapes width capacity).map SpacePool.ofShape).sum + bodyScratchSpace kind width capacity

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The sampled scalar must exist before the complete scalar fold and final unpack run. -/
def depthBound (duration : Resource.Event model → Nat) (width capacity : Nat) : Nat :=
  OffsetSampler.Native.depthBound duration capacity +
    (ScalarMul.Native.Runtime.Input.depthBound duration width capacity +
      duration (unpackEvent model width))

private lemma body_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (body (model := model) input cells output).Path) :
    (body (model := model) input cells output).resourcePool path ≤
      envelope model width capacity := by
  change ResourcePool.ofList
    ((OffsetSampler.Native.into (model := model) (EllipticCurve.Input.orderRef input)
      (scalarCell cells)).eventTrace path.1 ++
      ((multiply (model := model) input cells).eventTrace path.2.1 ++
        (BitWord.instruction (execution := model) (finishOp cells output)).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    BitWord.bitWord_instruction_eventTrace]
  rw [show (finishOp cells output).label =
    .nominalEncoding (.unpackEllipticCurvePoint width) from rfl]
  exact add_le_add (OffsetSampler.Native.into_pool_le _ _ path.1)
    (add_le_add (ScalarMul.Native.Runtime.Input.into_pool_le _ _ _ path.2.1) le_rfl)

/-- Real allocation and release preserve all native events in the three executed stages. -/
lemma into_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).resourcePool path ≤ envelope model width capacity := by
  exact withCellsFrom_pool_le (Transport.id ctx) (shapes width capacity)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells (transport.liftWrite output))
    (envelope model width capacity)
    (fun cells _ transport _ selected => body_pool_le _ _ _ selected) path

private lemma body_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) input cells output).Path) :
    (body (model := model) input cells output).depth duration path ≤
      depthBound duration width capacity := by
  change (OffsetSampler.Native.into (model := model) (EllipticCurve.Input.orderRef input)
    (scalarCell cells)).depth duration path.1 +
      ((multiply (model := model) input cells).depth duration path.2.1 +
        (BitWord.instruction (execution := model) (finishOp cells output)).depth
          duration path.2.2) ≤ _
  rw [BitWord.bitWord_instruction_depth]
  rw [show (finishOp cells output).label =
    .nominalEncoding (.unpackEllipticCurvePoint width) from rfl]
  exact Nat.add_le_add (OffsetSampler.Native.into_depth_le _ _ duration path.1)
    (Nat.add_le_add_right
      (ScalarMul.Native.Runtime.Input.into_depth_le _ _ _ duration path.2.1) _)

/-- The same complete program has the stated serial native-duration bound. -/
lemma into_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (duration : Resource.Event model → Nat)
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).depth duration path ≤
      depthBound duration width capacity := by
  exact withCellsFrom_depth_le (Transport.id ctx) (shapes width capacity)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells (transport.liftWrite output))
    duration (depthBound duration width capacity)
    (fun cells _ transport _ selected => body_depth_le _ _ _ duration selected) path

private lemma body_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (body (model := model) input cells output).Path) :
    (body (model := model) input cells output).peakResidentSpace path ≤
      bodyScratchSpace model.kind width capacity + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (OffsetSampler.Native.into_resident_le _ _ path.1).trans
      (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) (ctx.residentSpace axis))
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (ScalarMul.Native.Runtime.Input.into_resident_le _ _ _ path.2.1).trans
        (fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) (ctx.residentSpace axis))
    · exact (Circuit.peakResidentSpace_classical _ path.2.2).le.trans
        (le_add_of_nonneg_left zero_le)

private lemma body_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (body (model := model) input cells output).Path) :
    (body (model := model) input cells output).peakAuxiliarySpace path ≤
      bodyScratchSpace model.kind width capacity + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (OffsetSampler.Native.into_auxiliary_le _ _ path.1).trans
      (fun axis => Nat.add_le_add_right (Nat.le_max_left _ _) (ctx.auxiliarySpace axis))
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (ScalarMul.Native.Runtime.Input.into_auxiliary_le _ _ _ path.2.1).trans
        (fun axis => Nat.add_le_add_right (Nat.le_max_right _ _) (ctx.auxiliarySpace axis))
    · exact (Circuit.peakAuxiliarySpace_classical _ path.2.2).le.trans
        (le_add_of_nonneg_left zero_le)

/-- Both real private cells and the entire caller remain charged at the resident peak. -/
lemma into_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).peakResidentSpace path ≤
      scratchSpace model.kind width capacity + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (shapes width capacity)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells (transport.liftWrite output))
    (bodyScratchSpace model.kind width capacity)
    (fun cells _ transport _ selected => body_resident_le _ _ _ selected) path

/-- Auxiliary roles include both real work cells and the largest live arithmetic scope. -/
lemma into_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).peakAuxiliarySpace path ≤
      scratchSpace model.kind width capacity + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (shapes width capacity)
    (fun cells _ transport _ =>
      body (model := model) (transport.liftInput input) cells (transport.liftWrite output))
    (bodyScratchSpace model.kind width capacity)
    (fun cells _ transport _ selected => body_auxiliary_le _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
