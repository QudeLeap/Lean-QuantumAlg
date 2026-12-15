/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Resources

/-!
# Actual native costs of fresh retained runtime tables

The real allocation emits no native operation event. Every actual instruction
in the paid p/a copy, signed-point preprocessing and finite tables is charged
by the same independent envelope. Arbitrary duration weights are supported.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Retaining the actual table cells adds no event to the complete paid native preparation. -/
lemma retainPrepareFrom_pool_le (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width))
    (path : (retainPrepareFrom (model := model) baseCount modulus coefficient base target).Path) :
    (retainPrepareFrom (model := model) baseCount modulus coefficient
      base target).resourcePool path ≤ envelope model width baseCount := by
  let shapes := sharedShapes width (2 * (baseCount + 1))
  let lift := RetainedCells.transport ctx shapes
  have allocated :
      (RetainedCells.allocate (model := model) ctx shapes).resourcePool path.1 = 0 := by
    rw [Circuit.resourcePool, RetainedCells.allocate_eventTrace]
    rfl
  have prepared := prepareFrom_pool_le (model := model) (retainedFrame ctx width baseCount)
    (lift.liftInput modulus) (lift.liftInput coefficient)
    (lift.liftInput base) (lift.liftInput target) path.2
  have actual := Accounting.seq_pool_le _ _ 0 _ path allocated.le prepared
  exact actual.trans_eq (zero_add _)

/-- The same retained execution admits arbitrary nonnegative native durations. -/
lemma retainPrepareFrom_depth_le (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) (duration : Resource.Event model → Nat)
    (path : (retainPrepareFrom (model := model) baseCount modulus coefficient base target).Path) :
    (retainPrepareFrom (model := model) baseCount modulus coefficient
      base target).depth duration path ≤
        ResourcePool.weightedCount duration (envelope model width baseCount) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path
    (retainPrepareFrom_pool_le baseCount modulus coefficient base target path)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
