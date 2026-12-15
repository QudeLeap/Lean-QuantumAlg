/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation

/-!
# Complete actual records of the empty small-order allocation arm

The already computed scalar and decision remain caller entries of this arm.
Its real retain instructions initialize only the extra offset/table cells and
preserve the complete hidden state, external reference and incoming history.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

attribute [local implicit_reducible] blank OffsetPoint.Runtime.Preparation.post

/-- The complete actual small-arm Store contains the same fresh cells as the large arm. -/
def blankStore {kind : ProblemKind} {ctx : RuntimeCtx kind} (width baseCount : Nat)
    (store : Store ctx) : Store (OffsetPoint.Runtime.Preparation.post ctx width baseCount) :=
  RetainedCells.pushStore (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))
    (store.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh)

/-- All existing caller values, including the small result, survive empty allocation. -/
lemma blankStore_read {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width baseCount : Nat) (store : Store ctx) {shape : CShape} (input : CInputRef ctx shape) :
    (blankStore width baseCount store).read
        (OffsetPoint.Runtime.Preparation.originalInput baseCount input) = store.read input :=
  (RetainedCells.pushStore_read_liftInput (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))
    (store.pushRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (OffsetPoint.Runtime.Preparation.afterOffset input)).trans
    (Store.read_pushRetained_underRetained store ctx.canonicalFreshKey
      (PointEquality.RawPointShape width) ctx.canonicalFreshKey_fresh input)

variable {model : ExecutionModel}

/-- The exact two-stage allocation path contains no sample outcome or native service event. -/
def blankPath (ctx : RuntimeCtx model.kind) (width baseCount : Nat) :
    (blank (model := model) ctx width baseCount).Path :=
  ((), RetainedCells.allocatePath (model := model) (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))))

/-- Empty allocation has its complete actual interpreter equation with arbitrary reference. -/
lemma blank_execute (ctx : RuntimeCtx model.kind) (width baseCount : Nat)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (blank (model := model) ctx width baseCount).execute environment Reference state =
      Eq.mp
        (congrArg
          (fun register : Register => ExecutionState
            (Store (OffsetPoint.Runtime.Preparation.post ctx width baseCount) ×
              (model.HiddenState ×
                (History × (blank (model := model) ctx width baseCount).Path)))
            (Register.prod register Reference))
          (OffsetPoint.Runtime.Preparation.post_register ctx width baseCount).symm)
        (state.mapClassical (fun entry =>
          (blankStore width baseCount entry.1,
            (entry.2.1, (entry.2.2, blankPath (model := model) ctx width baseCount))))) := by
  change (Circuit.seq (.retain ctx ctx.canonicalFreshKey (PointEquality.RawPointShape width)
    ctx.canonicalFreshKey_fresh)
    (RetainedCells.allocate (OffsetPoint.Runtime.resultCtx ctx width)
      (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1))))).execute
        environment Reference state = _
  rw [Circuit.execute_seq, RetainedCells.allocate_execute]
  dsimp only [State.mapHistory]
  rw [RetainedCells.mapClassical_register_transport
    (R := (OffsetPoint.Runtime.resultCtx ctx width).register)
    (S := (OffsetPoint.Runtime.Preparation.post ctx width baseCount).register)
    (Reference := Reference)
    (h := (OffsetPoint.Runtime.Preparation.post_register ctx width baseCount).symm)
    (first := Classical.decEq _)]
  rw [Circuit.execute_retain]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance),
    ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  congr 1
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
