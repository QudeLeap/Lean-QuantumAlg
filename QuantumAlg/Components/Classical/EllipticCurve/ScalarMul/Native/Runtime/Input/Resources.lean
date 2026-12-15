/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Space

/-!
# Paid modulus loading and complete live storage of scalar multiplication

The adapter adds one native copy before the existing scalar fold. Its fresh modulus
cell coexists with the scalar fold's cursor and largest active arithmetic scope.
Every bound retains the entire caller context, including the complete input
record and output destination.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input

open Execution ClassicalWorkspace

noncomputable section

/-- One event charges the actual full-width modulus copy. -/
def copyEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))

/-- One paid copy precedes the independent allowance for the complete scalar fold. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (width scalarWidth : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (copyEvent model width) + Runtime.scalarEnvelope model width scalarWidth

/-- The copied modulus remains live beside the scalar fold's maximum temporary storage. -/
def scratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((modulusShapes width).map SpacePool.ofShape).sum +
    Runtime.scalarScratchSpace kind width

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity scalarWidth : Nat}

/-- Copy and scalar fold have a serial dependency, charged at their actual native durations. -/
def depthBound (duration : Resource.Event model → Nat) (width scalarWidth : Nat) : Nat :=
  duration (copyEvent model width) + Runtime.scalarDepthLimit width scalarWidth duration

private lemma body_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (body (model := model) input modulus scalar output).Path) :
    (body (model := model) input modulus scalar output).resourcePool path ≤
      envelope model width scalarWidth := by
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (loadOp input modulus)).eventTrace path.1 ++
      (Runtime.scalarInto modulus (EllipticCurve.Input.coefficientARef input)
        (scalarBits scalar) (EllipticCurve.Input.generatorRef input) output).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add le_rfl (Runtime.scalarInto_pool_le _ _ _ _ _ path.2)

/-- Lexical modulus allocation retains every charged native instruction. -/
lemma into_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (into (model := model) input scalar output).Path) :
    (into (model := model) input scalar output).resourcePool path ≤
      envelope model width scalarWidth := by
  exact withCellsFrom_pool_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftInput scalar)
        (transport.liftWrite output))
    (envelope model width scalarWidth)
    (fun cells _ transport _ selected => body_pool_le _ _ _ _ selected) path

private lemma body_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) input modulus scalar output).Path) :
    (body (model := model) input modulus scalar output).depth duration path ≤
      depthBound duration width scalarWidth := by
  change (BitWord.instruction (execution := model) (loadOp input modulus)).depth duration path.1 +
    (Runtime.scalarInto modulus (EllipticCurve.Input.coefficientARef input)
      (scalarBits scalar) (EllipticCurve.Input.generatorRef input) output).depth duration path.2 ≤ _
  rw [BitWord.bitWord_instruction_depth]
  exact Nat.add_le_add_left (Runtime.scalarInto_depth_le _ _ _ _ _ duration path.2) _

/-- The real allocation, copy, scalar fold, and release satisfy one serial duration allowance. -/
lemma into_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (into (model := model) input scalar output).Path) :
    (into (model := model) input scalar output).depth duration path ≤
      depthBound duration width scalarWidth := by
  exact withCellsFrom_depth_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftInput scalar)
        (transport.liftWrite output))
    duration (depthBound duration width scalarWidth)
    (fun cells _ transport _ selected => body_depth_le _ _ _ _ duration selected) path

private lemma body_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (body (model := model) input modulus scalar output).Path) :
    (body (model := model) input modulus scalar output).peakResidentSpace path ≤
      Runtime.scalarScratchSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classical _ path.1).le.trans
      (le_add_of_nonneg_left zero_le)
  · exact Runtime.scalarInto_resident_le _ _ _ _ _ path.2

private lemma body_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (body (model := model) input modulus scalar output).Path) :
    (body (model := model) input modulus scalar output).peakAuxiliarySpace path ≤
      Runtime.scalarScratchSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.1).le.trans
      (le_add_of_nonneg_left zero_le)
  · exact Runtime.scalarInto_auxiliary_le _ _ _ _ _ path.2

/-- Resident peak counts the entire caller, copied modulus, and reusable scalar fold workspace. -/
lemma into_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (into (model := model) input scalar output).Path) :
    (into (model := model) input scalar output).peakResidentSpace path ≤
      scratchSpace model.kind width + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftInput scalar)
        (transport.liftWrite output))
    (Runtime.scalarScratchSpace model.kind width)
    (fun cells _ transport _ selected => body_resident_le _ _ _ _ selected) path

/-- Auxiliary peak retains the same live modulus and all caller auxiliary ownership. -/
lemma into_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width))
    (path : (into (model := model) input scalar output).Path) :
    (into (model := model) input scalar output).peakAuxiliarySpace path ≤
      scratchSpace model.kind width + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftInput scalar)
        (transport.liftWrite output))
    (Runtime.scalarScratchSpace model.kind width)
    (fun cells _ transport _ selected => body_auxiliary_le _ _ _ _ selected) path

/-- Fresh point retention contributes no native event but retains every paid scalar instruction. -/
lemma retained_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (path : (retained (model := model) input scalar).Path) :
    (retained (model := model) input scalar).resourcePool path ≤
      envelope model width scalarWidth := into_pool_le _ _ _ path.2

/-- The retained result has the same actual serial event-duration allowance. -/
lemma retained_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (duration : Resource.Event model → Nat)
    (path : (retained (model := model) input scalar).Path) :
    (retained (model := model) input scalar).depth duration path ≤
      depthBound duration width scalarWidth := by
  change 0 + _ ≤ _
  rw [zero_add]
  exact into_depth_le _ _ _ duration path.2

/-- The fresh point, copied modulus, temporary arithmetic and complete caller all count. -/
lemma retained_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (path : (retained (model := model) input scalar).Path) :
    (retained (model := model) input scalar).peakResidentSpace path ≤
      scratchSpace model.kind width + SpacePool.ofShape (PointShape width) + ctx.residentSpace := by
  let inner := resultCtx ctx width
  let continuation := into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (scalar.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (resultRef ctx width)
  have entered : (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh).peakResidentSpace path.1 ≤ inner.residentSpace := by
    change SpacePool.max ctx.residentSpace (SpacePool.max inner.residentSpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (fun axis => Nat.le_add_left _ _) le_rfl
  have whole := Circuit.peakResidentSpace_seq
    (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh) continuation path
  refine whole.le.trans ?_
  have bound := SpacePool.max_le
    (entered.trans (fun axis => Nat.le_add_left (inner.residentSpace axis)
      (scratchSpace model.kind width axis))) (into_resident_le _ _ _ path.2)
  intro axis
  simpa only [inner, resultCtx, continuation, RuntimeCtx.residentSpace_addRetained,
    Pi.add_apply, Nat.add_assoc] using bound axis

/-- The fresh point, copied modulus, temporary arithmetic and complete caller all count. -/
lemma retained_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (path : (retained (model := model) input scalar).Path) :
    (retained (model := model) input scalar).peakAuxiliarySpace path ≤
      scratchSpace model.kind width + SpacePool.ofShape (PointShape width) + ctx.auxiliarySpace
          := by
  let inner := resultCtx ctx width
  let continuation := into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (scalar.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (resultRef ctx width)
  have entered : (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh).peakAuxiliarySpace path.1 ≤ inner.auxiliarySpace := by
    change SpacePool.max ctx.auxiliarySpace (SpacePool.max inner.auxiliarySpace 0) ≤ _
    rw [SpacePool.max_zero]
    exact SpacePool.max_le (fun axis => Nat.le_add_left _ _) le_rfl
  have whole := Circuit.peakAuxiliarySpace_seq
    (Circuit.retain (model := model) ctx ctx.canonicalFreshKey (PointShape width)
      ctx.canonicalFreshKey_fresh) continuation path
  refine whole.le.trans ?_
  have bound := SpacePool.max_le
    (entered.trans (fun axis => Nat.le_add_left (inner.auxiliarySpace axis)
      (scratchSpace model.kind width axis))) (into_auxiliary_le _ _ _ path.2)
  intro axis
  simpa only [inner, resultCtx, continuation, RuntimeCtx.auxiliarySpace_addRetained,
    Pi.add_apply, Nat.add_assoc] using bound axis

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input
