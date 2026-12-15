/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Size
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Space
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Size

/-!
# All costs of the actual sampled-offset and table sequence

Independent allowances charge the sampler, scalar multiplication, unpack,
original p/a copies and complete G/Q tables. Sequential scopes reuse their
scratch while the actual raw offset remains retained throughout both stages.
The same native pool controls arbitrary event durations and both caller
space roles remain explicit.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation

open Execution

noncomputable section

/-- The independent pool contains every paid native operation of both actual stages. -/
def envelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity baseCount : Nat) : ResourcePool model :=
  Runtime.envelope model width capacity +
    WindowTables.Outer.Preparation.Signed.Runtime.envelope model width baseCount

/-- The actual raw offset stays live while the two sequential scratch phases share capacity. -/
def additionalSpace (kind : ProblemKind) (width capacity baseCount : Nat) : SpacePool kind :=
  SpacePool.max (scratchSpace kind width capacity)
    (WindowTables.Outer.Preparation.Signed.Runtime.retainedSpace kind width baseCount) +
      SpacePool.ofShape (PointEquality.RawPointShape width)

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The complete actual sequence fits the independent sum of both native envelopes. -/
lemma code_pool_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).resourcePool path ≤
      envelope model width capacity baseCount :=
  WindowTables.Accounting.seq_pool_le _ _ _ _ path (retained_pool_le input path.1)
    (WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom_pool_le
      baseCount _ _ _ _ path.2)

/-- Arbitrary nonnegative event durations refer to the same actual two-stage execution. -/
lemma code_depth_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (duration : Resource.Event model → Nat) (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).depth duration path ≤
      ResourcePool.weightedCount duration (envelope model width capacity baseCount) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path
    (code_pool_le baseCount input path)

/-- Every retained offset/table bit and original resident caller role remains charged. -/
lemma code_resident_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).peakResidentSpace path ≤
      additionalSpace model.kind width capacity baseCount + ctx.residentSpace := by
  have whole := Circuit.peakResidentSpace_seq (retained (model := model) input)
    (tables baseCount input) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · have bound := retained_resident_le input path.1
    intro axis
    exact (bound axis).trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.le_max_left _ _) _) _)
  · have bound := WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom_resident
      baseCount (afterOffset (EllipticCurve.Input.modulusRef input))
      (afterOffset (EllipticCurve.Input.coefficientARef input))
      (afterOffset (EllipticCurve.Input.generatorRef input))
      (afterOffset (EllipticCurve.Input.targetRef input)) path.2
    intro axis
    refine (bound axis).trans ?_
    change WindowTables.Outer.Preparation.Signed.Runtime.retainedSpace
        model.kind width baseCount axis +
      (SpacePool.ofShape (PointEquality.RawPointShape width) axis + ctx.residentSpace axis) ≤
        (Nat.max (scratchSpace model.kind width capacity axis)
          (WindowTables.Outer.Preparation.Signed.Runtime.retainedSpace
            model.kind width baseCount axis) +
          SpacePool.ofShape (PointEquality.RawPointShape width) axis) + ctx.residentSpace axis
    rw [Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- Every retained offset/table bit and original auxiliary caller role remains charged. -/
lemma code_auxiliary_le (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (path : (code (model := model) baseCount input).Path) :
    (code (model := model) baseCount input).peakAuxiliarySpace path ≤
      additionalSpace model.kind width capacity baseCount + ctx.auxiliarySpace := by
  have whole := Circuit.peakAuxiliarySpace_seq (retained (model := model) input)
    (tables baseCount input) path
  refine whole.le.trans (SpacePool.max_le ?_ ?_)
  · have bound := retained_auxiliary_le input path.1
    intro axis
    exact (bound axis).trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.le_max_left _ _) _) _)
  · have bound := WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom_auxiliary
      baseCount (afterOffset (EllipticCurve.Input.modulusRef input))
      (afterOffset (EllipticCurve.Input.coefficientARef input))
      (afterOffset (EllipticCurve.Input.generatorRef input))
      (afterOffset (EllipticCurve.Input.targetRef input)) path.2
    intro axis
    refine (bound axis).trans ?_
    change WindowTables.Outer.Preparation.Signed.Runtime.retainedSpace
        model.kind width baseCount axis +
      (SpacePool.ofShape (PointEquality.RawPointShape width) axis + ctx.auxiliarySpace axis) ≤
        (Nat.max (scratchSpace model.kind width capacity axis)
          (WindowTables.Outer.Preparation.Signed.Runtime.retainedSpace
            model.kind width baseCount axis) +
          SpacePool.ofShape (PointEquality.RawPointShape width) axis) + ctx.auxiliarySpace axis
    rw [Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

/-- Both complete stored programs and the connecting sequence node count exactly once. -/
lemma code_size (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    (code (model := model) baseCount input).size =
      1208 * capacity + 9060 * baseCount + 104 := by
  rw [code, Circuit.circuit_seq_size, retained_size]
  change 1 + (1208 * capacity + 38) +
    (WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom
      (model := model) baseCount _ _ _ _).size = _
  rw [WindowTables.Outer.Preparation.Signed.Runtime.retainPrepareFrom_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime.Preparation
