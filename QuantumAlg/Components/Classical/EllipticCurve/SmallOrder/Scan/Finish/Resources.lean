/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Costs of materializing the optional scalar at its public width

Equal widths retain one native pack and no workspace. Different widths
charge the actual resize, correctly sized pack, and one lexical word.
The word is live only during this final stage.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish

open Execution ClassicalWorkspace

noncomputable section

/-- The materialized optional word has the actual public output width. -/
def packEvent (model : ExecutionModel) [BitWord.Selected model] (outputWidth : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.packOption outputWidth)))

/-- The native resize retains both its source and destination capacities. -/
def resizeEvent (model : ExecutionModel) [BitWord.Selected model]
    (capacity outputWidth : Nat) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordResize capacity outputWidth))

/-- The finishing allowance contains exactly its selected native instruction labels. -/
def envelope (model : ExecutionModel) [BitWord.Selected model]
    (capacity outputWidth : Nat) : ResourcePool model :=
  if outputWidth = capacity then ResourcePool.singleton (packEvent model outputWidth)
  else ResourcePool.singleton (resizeEvent model capacity outputWidth) +
    ResourcePool.singleton (packEvent model outputWidth)

/-- Only the different-width output stage allocates a temporary word. -/
def additionalSpace (kind : ProblemKind) (capacity outputWidth : Nat) : SpacePool kind :=
  if outputWidth = capacity then 0 else ((scratchShapes outputWidth).map SpacePool.ofShape).sum

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {capacity outputWidth : Nat}

/-- The native resize precedes packing whenever capacities differ. -/
def depthBound (duration : Resource.Event model → Nat) (capacity outputWidth : Nat) : Nat :=
  if outputWidth = capacity then duration (packEvent model outputWidth)
  else duration (resizeEvent model capacity outputWidth) + duration (packEvent model outputWidth)

private lemma widenedBody_pool (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (temporary : CWriteRef ctx (.unsignedWord outputWidth))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (widenedBody (model := model) found counter temporary output).Path) :
    (widenedBody (model := model) found counter temporary output).resourcePool path =
      ResourcePool.singleton (resizeEvent model capacity outputWidth) +
        ResourcePool.singleton (packEvent model outputWidth) := by
  change ResourcePool.ofList (_ ++ _) = _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace,
    BitWord.bitWord_instruction_eventTrace]
  rfl

/-- Every real finishing path pays its resize and pack, with no fictitious free conversion. -/
lemma into_pool_le (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) found counter output).Path) :
    (into (model := model) found counter output).resourcePool path ≤
      envelope model capacity outputWidth := by
  revert path
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same, envelope, ite_eq_left rfl]
    intro path
    exact (congrArg ResourcePool.ofList
      (BitWord.bitWord_instruction_eventTrace _ path)).le
  · rw [into_different found counter output equal, envelope, ite_eq_right equal]
    intro path
    exact withCellsFrom_pool_le (Transport.id ctx) (scratchShapes outputWidth)
      (fun cells _ transport _ => widenedBody (transport.liftInput found)
        (transport.liftInput counter) cells.head.ref (transport.liftWrite output)) _
      (fun cells _ transport _ selected => (widenedBody_pool _ _ _ _ selected).le) path

/-- Actual serial durations include the full-width native output instructions. -/
lemma into_depth_le (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (duration : Resource.Event model → Nat)
    (path : (into (model := model) found counter output).Path) :
    (into (model := model) found counter output).depth duration path ≤
      depthBound duration capacity outputWidth := by
  revert path
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same, depthBound, ite_eq_left rfl]
    intro path
    exact (BitWord.bitWord_instruction_depth _ duration path).le
  · rw [into_different found counter output equal, depthBound, ite_eq_right equal]
    intro path
    apply withCellsFrom_depth_le (Transport.id ctx) (scratchShapes outputWidth)
      (fun cells _ transport _ => widenedBody (transport.liftInput found)
        (transport.liftInput counter) cells.head.ref (transport.liftWrite output)) duration _ _ path
    intro inner cells distinct transport separated selected
    change _ + _ ≤ _
    exact Nat.add_le_add (BitWord.bitWord_instruction_depth _ duration selected.1).le
      (BitWord.bitWord_instruction_depth _ duration selected.2).le

/-- The output word coexists with the complete resident caller context. -/
lemma into_resident_le (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) found counter output).Path) :
    (into (model := model) found counter output).peakResidentSpace path ≤
      additionalSpace model.kind capacity outputWidth + ctx.residentSpace := by
  revert path
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same, additionalSpace, ite_eq_left rfl, zero_add]
    intro path
    exact (Circuit.peakResidentSpace_classical _ path).le
  · rw [into_different found counter output equal, additionalSpace, ite_eq_right equal]
    unfold widened withCells
    intro path
    simpa only [add_zero] using
      withCellsFrom_resident_le (Transport.id ctx) (scratchShapes outputWidth)
        (fun cells _ transport _ => widenedBody (transport.liftInput found)
          (transport.liftInput counter) cells.head.ref (transport.liftWrite output)) 0
        (by
          intro inner cells distinct transport separated selected
          refine (Circuit.peakResidentSpace_seq _ _ selected).le.trans ?_
          apply SpacePool.max_le
          · exact (Circuit.peakResidentSpace_classical _ selected.1).le.trans
              (le_add_of_nonneg_left zero_le)
          · exact (Circuit.peakResidentSpace_classical _ selected.2).le.trans
              (le_add_of_nonneg_left zero_le)) path

/-- The sole lexical word is charged in the full auxiliary peak. -/
lemma into_auxiliary_le (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into (model := model) found counter output).Path) :
    (into (model := model) found counter output).peakAuxiliarySpace path ≤
      additionalSpace model.kind capacity outputWidth + ctx.auxiliarySpace := by
  revert path
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same, additionalSpace, ite_eq_left rfl, zero_add]
    intro path
    exact (Circuit.peakAuxiliarySpace_classical _ path).le
  · rw [into_different found counter output equal, additionalSpace, ite_eq_right equal]
    unfold widened withCells
    intro path
    simpa only [add_zero] using
      withCellsFrom_auxiliary_le (Transport.id ctx) (scratchShapes outputWidth)
        (fun cells _ transport _ => widenedBody (transport.liftInput found)
          (transport.liftInput counter) cells.head.ref (transport.liftWrite output)) 0
        (by
          intro inner cells distinct transport separated selected
          refine (Circuit.peakAuxiliarySpace_seq _ _ selected).le.trans ?_
          apply SpacePool.max_le
          · exact (Circuit.peakAuxiliarySpace_classical _ selected.1).le.trans
              (le_add_of_nonneg_left zero_le)
          · exact (Circuit.peakAuxiliarySpace_classical _ selected.2).le.trans
              (le_add_of_nonneg_left zero_le)) path

/-- Syntax includes the actual scope and sequential node for unequal-width output. -/
lemma into_size (found : CInputRef ctx .bit)
    (counter : CInputRef ctx (.unsignedWord capacity))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth))) :
    (into (model := model) found counter output).size =
      if outputWidth = capacity then 1 else 4 := by
  by_cases equal : outputWidth = capacity
  · subst outputWidth
    rw [into_same, ite_eq_left rfl]
    rfl
  · rw [into_different found counter output equal, ite_eq_right equal]
    exact withCells_size ctx (scratchShapes outputWidth)
      (fun cells _ transport _ => widenedBody (transport.liftInput found)
        (transport.liftInput counter) cells.head.ref (transport.liftWrite output))
      3 (fun cells _ transport _ => rfl)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan.Finish
