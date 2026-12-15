/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # The lexical result copy charges both native instructions and the full temporary cell -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Output

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private def unpackEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.unpackOption width)))

private def packEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.packOption width)))

private def transferEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (unpackEvent model width) + ResourcePool.singleton (packEvent model width)

private def transferSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((transferCells width).map SpacePool.ofShape).sum

variable (input : CInputRef ctx (.option (.unsignedWord width)))
  (output : CWriteRef ctx (.option (.unsignedWord width)))

private lemma transfer_body_pool (temporary : CWriteRef ctx (.product .bit (.unsignedWord width)))
    (path : (transferBody (model := model) input temporary output).Path) :
    (transferBody (model := model) input temporary output).resourcePool path =
      transferEnvelope model width := by
  change ResourcePool.ofList (_ ++ _) = _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace,
    BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma transfer_pool (path : (transfer (model := model) input output).Path) :
    (transfer (model := model) input output).resourcePool path ≤ transferEnvelope model width :=
  withCellsFrom_pool_le (Transport.id ctx) (transferCells width)
    (fun cells _ transport _ =>
      transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output)) _
    (fun _ _ _ _ selected => (transfer_body_pool _ _ _ selected).le) path

private lemma transfer_depth (duration : Resource.Event model → Nat)
    (path : (transfer (model := model) input output).Path) :
    (transfer (model := model) input output).depth duration path ≤
      duration (unpackEvent model width) + duration (packEvent model width) := by
  apply withCellsFrom_depth_le (Transport.id ctx) (transferCells width)
    (fun cells _ transport _ =>
      transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    duration _ _ path
  intro inner cells distinct transport separated selected
  change _ + _ ≤ _
  exact Nat.add_le_add (BitWord.bitWord_instruction_depth _ duration selected.1).le
    (BitWord.bitWord_instruction_depth _ duration selected.2).le

private lemma transfer_resident (path : (transfer (model := model) input output).Path) :
    (transfer (model := model) input output).peakResidentSpace path ≤
      transferSpace model.kind width + ctx.residentSpace := by
  unfold transfer withCells transferSpace
  simpa only [add_zero] using
    withCellsFrom_resident_le (Transport.id ctx) (transferCells width)
      (fun cells _ transport _ =>
        transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        refine (Circuit.peakResidentSpace_seq _ _ selected).le.trans ?_
        apply SpacePool.max_le
        · exact (Circuit.peakResidentSpace_classical _ selected.1).le.trans
            (le_add_of_nonneg_left zero_le)
        · exact (Circuit.peakResidentSpace_classical _ selected.2).le.trans
            (le_add_of_nonneg_left zero_le)) path

private lemma transfer_auxiliary (path : (transfer (model := model) input output).Path) :
    (transfer (model := model) input output).peakAuxiliarySpace path ≤
      transferSpace model.kind width + ctx.auxiliarySpace := by
  unfold transfer withCells transferSpace
  simpa only [add_zero] using
    withCellsFrom_auxiliary_le (Transport.id ctx) (transferCells width)
      (fun cells _ transport _ =>
        transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        refine (Circuit.peakAuxiliarySpace_seq _ _ selected).le.trans ?_
        apply SpacePool.max_le
        · exact (Circuit.peakAuxiliarySpace_classical _ selected.1).le.trans
            (le_add_of_nonneg_left zero_le)
        · exact (Circuit.peakAuxiliarySpace_classical _ selected.2).le.trans
            (le_add_of_nonneg_left zero_le)) path

private lemma transfer_size : (transfer (model := model) input output).size = 4 :=
  withCells_size ctx (transferCells width)
    (fun cells _ transport _ =>
      transferBody (transport.liftInput input) cells.head.ref (transport.liftWrite output))
    3 (fun _ _ _ _ => rfl)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Output
