/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Space

/-!
# Paid modulus loading and complete live storage of bounded input search

The adapter adds one native copy before the existing scan. Its fresh modulus
cell coexists with the scan's cursor and largest active arithmetic scope.
Every bound retains the entire caller context, including the complete input
record and output destination.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input

open Execution ClassicalWorkspace

noncomputable section

/-- One event charges the actual full-width modulus copy. -/
def copyEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordUnary .copy (width + 1)))

/-- One paid copy precedes the independent allowance for the complete scan. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (width capacity outputWidth : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (copyEvent model width) + Scan.envelope model width capacity outputWidth

/-- The copied modulus remains live beside the scan's maximum temporary storage. -/
def scratchSpace (kind : ProblemKind) (width capacity outputWidth : Nat) : SpacePool kind :=
  ((modulusShapes width).map SpacePool.ofShape).sum +
    Scan.scratchSpace kind width capacity outputWidth

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

/-- Copy and scan have a serial dependency, charged at their actual native durations. -/
def depthBound (duration : Resource.Event model → Nat) (width capacity outputWidth : Nat) : Nat :=
  duration (copyEvent model width) + Scan.depthBound duration width capacity outputWidth

private lemma body_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body (model := model) input modulus output).Path) :
    (body (model := model) input modulus output).resourcePool path ≤
      envelope model width capacity outputWidth := by
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (loadOp input modulus)).eventTrace path.1 ++
      (Scan.into capacity modulus (EllipticCurve.Input.coefficientARef input)
        (EllipticCurve.Input.generatorRef input) (EllipticCurve.Input.targetRef input)
        output).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add le_rfl (Scan.into_pool_le (capacity := capacity) _ _ _ _ _ path.2)

/-- Lexical modulus allocation retains every charged native instruction. -/
lemma into_pool_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).resourcePool path ≤
      envelope model width capacity outputWidth := by
  exact withCellsFrom_pool_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (envelope model width capacity outputWidth)
    (fun cells _ transport _ selected => body_pool_le _ _ _ selected) path

private lemma body_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) input modulus output).Path) :
    (body (model := model) input modulus output).depth duration path ≤
      depthBound duration width capacity outputWidth := by
  change (BitWord.instruction (execution := model) (loadOp input modulus)).depth duration path.1 +
    (Scan.into capacity modulus (EllipticCurve.Input.coefficientARef input)
      (EllipticCurve.Input.generatorRef input) (EllipticCurve.Input.targetRef input)
      output).depth duration path.2 ≤ _
  rw [BitWord.bitWord_instruction_depth]
  exact Nat.add_le_add_left (Scan.into_depth_le (capacity := capacity) _ _ _ _ _ duration path.2) _

/-- The real allocation, copy, scan, and release satisfy one serial duration allowance. -/
lemma into_depth_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (duration : Resource.Event model → Nat)
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).depth duration path ≤
      depthBound duration width capacity outputWidth := by
  exact withCellsFrom_depth_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    duration (depthBound duration width capacity outputWidth)
    (fun cells _ transport _ selected => body_depth_le _ _ _ duration selected) path

private lemma body_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body (model := model) input modulus output).Path) :
    (body (model := model) input modulus output).peakResidentSpace path ≤
      Scan.scratchSpace model.kind width capacity outputWidth + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classical _ path.1).le.trans
      (le_add_of_nonneg_left zero_le)
  · exact Scan.into_resident_le (capacity := capacity) _ _ _ _ _ path.2

private lemma body_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body (model := model) input modulus output).Path) :
    (body (model := model) input modulus output).peakAuxiliarySpace path ≤
      Scan.scratchSpace model.kind width capacity outputWidth + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.1).le.trans
      (le_add_of_nonneg_left zero_le)
  · exact Scan.into_auxiliary_le (capacity := capacity) _ _ _ _ _ path.2

/-- Resident peak counts the entire caller, copied modulus, and reusable scan workspace. -/
lemma into_resident_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).peakResidentSpace path ≤
      scratchSpace model.kind width capacity outputWidth + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (Scan.scratchSpace model.kind width capacity outputWidth)
    (fun cells _ transport _ selected => body_resident_le _ _ _ selected) path

/-- Auxiliary peak retains the same live modulus and all caller auxiliary ownership. -/
lemma into_auxiliary_le (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) input output).Path) :
    (into (model := model) input output).peakAuxiliarySpace path ≤
      scratchSpace model.kind width capacity outputWidth + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (modulusShapes width)
    (fun cells _ transport _ =>
      body (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    (Scan.scratchSpace model.kind width capacity outputWidth)
    (fun cells _ transport _ selected => body_auxiliary_le _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Input
