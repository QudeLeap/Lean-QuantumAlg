/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine.Resources

/-!
# Actual stored-modulus resources of generic classical addition

Both actual shared-modulus subtractions precede the common affine tail. Every
real arithmetic instruction is charged, with no modulus reload. The two persistent slope operands
coexist with the larger active prefix or complete tail allocation.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Field.Native.Shared

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The two actual subtractions precede the affine allowance. -/
def genericEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  ResourcePool.ofList (subTrace model width) +
    (ResourcePool.ofList (subTrace model width) + affineEnvelope model width)

/-- Every native duration in both subtractions precedes the tail allowance. -/
def genericDepthLimit {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (duration : Resource.Event model → Nat) : Nat :=
  ((subTrace model width).map duration).sum +
    (((subTrace model width).map duration).sum + affineDepthLimit width duration)

/-- Prefix arithmetic and the complete affine allocation occupy successive real scopes. -/
def genericActiveSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (sharedSubScratchSpace kind width)
    (((affineShapes width).map SpacePool.ofShape).sum + affineActiveSpace kind width)

private lemma genericBody_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericBody modulus leftX leftY rightX rightY numerator denominator output).Path) :
    (genericBody modulus leftX leftY rightX rightY numerator denominator output).resourcePool path ≤
      genericEnvelope model width := by
  change ResourcePool.ofList
    ((Field.Native.Shared.subIntoWord rightY leftY modulus numerator).eventTrace path.1 ++
      ((Field.Native.Shared.subIntoWord rightX leftX modulus denominator).eventTrace path.2.1 ++
        (affineInto modulus leftX rightX leftY (classifierRead numerator)
        (classifierRead denominator) output).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add (sharedSubIntoWord_resourcePool _ _ _ _ path.1).le
    (add_le_add (sharedSubIntoWord_resourcePool _ _ _ _ path.2.1).le
      (affineInto_pool_le _ _ _ _ _ _ _ path.2.2))

private lemma genericBody_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (genericBody modulus leftX leftY rightX rightY numerator denominator output).Path) :
    (genericBody modulus leftX leftY rightX rightY numerator denominator output).depth duration
      path ≤
      genericDepthLimit width duration :=
  Nat.add_le_add (sharedSubIntoWord_durationDepth _ _ _ _ duration path.1).le
    (Nat.add_le_add (sharedSubIntoWord_durationDepth _ _ _ _ duration path.2.1).le
      (affineInto_depth_le _ _ _ _ _ _ _ duration path.2.2))

private lemma genericBody_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (genericBody modulus leftX leftY rightX rightY numerator denominator output).Path) :
    (genericBody modulus leftX leftY rightX rightY numerator denominator output).depth duration
      path =
      (((genericBody modulus leftX leftY rightX rightY numerator denominator output).eventTrace
        path).map
        duration).sum := by
  have first := (sharedSubIntoWord_durationDepth rightY leftY modulus numerator duration
    path.1).trans
    (congrArg (fun events => (events.map duration).sum)
      (sharedSubIntoWord_eventTrace rightY leftY modulus numerator path.1).symm)
  have second := (sharedSubIntoWord_durationDepth rightX leftX modulus denominator duration
    path.2.1).trans
    (congrArg (fun events => (events.map duration).sum)
      (sharedSubIntoWord_eventTrace rightX leftX modulus denominator path.2.1).symm)
  change _ + (_ + _) = (List.map duration
    ((Field.Native.Shared.subIntoWord rightY leftY modulus numerator).eventTrace path.1 ++
      ((Field.Native.Shared.subIntoWord rightX leftX modulus denominator).eventTrace path.2.1 ++
        (affineInto modulus leftX rightX leftY (classifierRead numerator)
        (classifierRead denominator) output).eventTrace path.2.2))).sum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  exact congrArg₂ Nat.add first (congrArg₂ Nat.add second
    (affineInto_duration_eventTrace _ _ _ _ _ _ _ duration path.2.2))

/-- The actual generic native ledger retains both subtractions and the complete affine tail. -/
lemma genericInto_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericInto modulus left right output).Path) :
    (genericInto modulus left right output).resourcePool path ≤
      genericEnvelope model width := by
  exact withCellsFrom_property (Transport.id ctx) (genericShapes width)
    (fun cells _ transport _ =>
      genericBody (transport.liftWrite modulus) (.first (.second (transport.liftInput left)))
        (.second (.second (transport.liftInput left)))
        (.first (.second (transport.liftInput right)))
        (.second (.second (transport.liftInput right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output))
    (fun _ code => ∀ selected, code.resourcePool selected ≤ genericEnvelope model width)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      genericBody_pool_le _ _ _ _ _ _ _ _ selected) path

/-- Every actual generic path satisfies the serial duration allowance. -/
lemma genericInto_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (genericInto modulus left right output).Path) :
    (genericInto modulus left right output).depth duration path ≤
      genericDepthLimit width duration := by
  exact withCellsFrom_property (Transport.id ctx) (genericShapes width)
    (fun cells _ transport _ =>
      genericBody (transport.liftWrite modulus) (.first (.second (transport.liftInput left)))
        (.second (.second (transport.liftInput left)))
        (.first (.second (transport.liftInput right)))
        (.second (.second (transport.liftInput right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected ≤ genericDepthLimit width duration)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      genericBody_depth_le _ _ _ _ _ _ _ _ duration selected) path

/-- Selected generic durations equal the same actual native trace. -/
lemma genericInto_duration_eventTrace (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (duration : Resource.Event model → Nat)
    (path : (genericInto modulus left right output).Path) :
    (genericInto modulus left right output).depth duration path =
      (((genericInto modulus left right output).eventTrace
        path).map duration).sum := by
  exact withCellsFrom_property (Transport.id ctx) (genericShapes width)
    (fun cells _ transport _ =>
      genericBody (transport.liftWrite modulus) (.first (.second (transport.liftInput left)))
        (.second (.second (transport.liftInput left)))
        (.first (.second (transport.liftInput right)))
        (.second (.second (transport.liftInput right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output))
    (fun _ code => ∀ selected, code.depth duration selected =
      ((code.eventTrace selected).map duration).sum)
    (fun _ _ _ _ _ available => available)
    (fun cells _ transport _ selected =>
      genericBody_duration_eventTrace _ _ _ _ _ _ _ _ duration selected) path

private lemma genericBody_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericBody modulus leftX leftY rightX rightY numerator denominator output).Path) :
    (genericBody modulus leftX leftY rightX rightY numerator denominator output).peakResidentSpace
      path ≤ genericActiveSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (sharedSubIntoWord_resident _ _ _ _ path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans
      (SpacePool.max_le ?_ ?_)
    · exact (sharedSubIntoWord_resident _ _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (affineInto_resident_le _ _ _ _ _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Both persistent slope operands coexist with the largest active scope. -/
lemma genericInto_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericInto modulus left right output).Path) :
    (genericInto modulus left right output).peakResidentSpace path ≤
      ((genericShapes width).map SpacePool.ofShape).sum + genericActiveSpace model.kind width +
        ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (genericShapes width)
    (fun cells _ transport _ =>
      genericBody (transport.liftWrite modulus) (.first (.second (transport.liftInput left)))
        (.second (.second (transport.liftInput left)))
        (.first (.second (transport.liftInput right)))
        (.second (.second (transport.liftInput right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output))
    (genericActiveSpace model.kind width)
    (fun cells _ transport _ selected => genericBody_resident_le _ _ _ _ _ _ _ _ selected) path

private lemma genericBody_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericBody modulus leftX leftY rightX rightY numerator denominator output).Path) :
    (genericBody modulus leftX leftY rightX rightY numerator denominator output).peakAuxiliarySpace
      path ≤ genericActiveSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (sharedSubIntoWord_auxiliary _ _ _ _ path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans
      (SpacePool.max_le ?_ ?_)
    · exact (sharedSubIntoWord_auxiliary _ _ _ _ path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)
    · exact (affineInto_auxiliary_le _ _ _ _ _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- Both persistent slope operands coexist with the largest active scope. -/
lemma genericInto_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width))
    (path : (genericInto modulus left right output).Path) :
    (genericInto modulus left right output).peakAuxiliarySpace path ≤
      ((genericShapes width).map SpacePool.ofShape).sum + genericActiveSpace model.kind width +
        ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (genericShapes width)
    (fun cells _ transport _ =>
      genericBody (transport.liftWrite modulus) (.first (.second (transport.liftInput left)))
        (.second (.second (transport.liftInput left)))
        (.first (.second (transport.liftInput right)))
        (.second (.second (transport.liftInput right))) cells.tail.head.ref cells.head.ref
        (transport.liftWrite output))
    (genericActiveSpace model.kind width)
    (fun cells _ transport _ selected => genericBody_auxiliary_le _ _ _ _ _ _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
