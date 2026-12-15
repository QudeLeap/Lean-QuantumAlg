/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input.Preparation
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Seed
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Core.Execution.Classical.Retained.Read
import all QuantumAlg.Core.Execution.Classical.Retained.Execution
import all QuantumAlg.Core.Execution.State.Positive

/-! # Every actual retained and lexical push keeps the original three admitted values -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private def resultInputs : Inputs geometry G (resultContext geometry G) :=
  (readoutInputs geometry G (capacity geometry)).lift
    (RetainedCells.transport (measured geometry G) (resultShapes geometry))

private def allocateResult :
    Circuit (geometry.model G) (measured geometry G) (resultContext geometry G) :=
  RetainedCells.allocate (model := geometry.model G) (measured geometry G) (resultShapes geometry)

/-- Allocating the actual public result cell keeps the same original admitted values. -/
lemma allocateResult_matches (source : KnownOrderProblem G)
    (environment : (geometry.model G).Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (measured geometry G) Reference ((geometry.model G).HiddenState × H))
    (admitted : PositiveStores state
      (fun store => (readoutInputs geometry G (capacity geometry)).Matches store source)) :
    PositiveStores ((allocateResult geometry G).execute environment Reference state)
      (fun store => (resultInputs geometry G).Matches store source) := by
  let outer := measured geometry G
  let shapes := resultShapes geometry
  let original := readoutInputs geometry G (capacity geometry)
  let transport := RetainedCells.transport outer shapes
  let alloc := allocateResult geometry G
  let push := fun row : Store outer × ((geometry.model G).HiddenState × H) =>
    (RetainedCells.pushStore outer shapes row.1, (row.2.1,
      (row.2.2, RetainedCells.allocatePath (model := geometry.model G) outer shapes)))
  change PositiveStores (alloc.execute environment Reference state)
    (fun store => (original.lift transport).Matches store source)
  intro row live
  change 0 < (((RetainedCells.allocate (model := geometry.model G) outer shapes).execute
    environment Reference state).block row).mass at live
  rw [RetainedCells.allocate_execute environment outer shapes state] at live
  obtain ⟨earlier, placed, supported⟩ := (register_cast_mapClassical_positive_iff
    (RetainedCells.context_register outer shapes).symm (Classical.decEq _) state push row).mp live
  have same {shape : CShape} (read : CInputRef outer shape) :
      row.1.read (transport.liftInput read) = earlier.1.read read :=
    (congrArg (fun (store : Store (resultContext geometry G)) =>
      store.read (transport.liftInput read)) (congrArg Prod.fst placed)).symm.trans
      (RetainedCells.pushStore_read_liftInput outer shapes earlier.1 read)
  have fields := admitted earlier supported
  exact ⟨fields.geometry_eq, (congrArg CShape.Value.toNat (same _)).trans fields.order_eq,
    (same _).trans fields.generator_eq, (same _).trans fields.target_eq⟩

private lemma workspace_push_source {inner : RuntimeCtx .quantum} {Reference : Register}
    {H : Type} [Fintype H] (state : State inner Reference H)
    (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
    (row : Store (inner.addWorkspace key shape fresh) × H)
    (live : 0 < ((state.pushWorkspace key shape fresh).block row).mass) :
    ∃ prior : Store inner × H,
      prior.1.pushWorkspace key shape fresh = row.1 ∧ 0 < (state.block prior).mass := by
  unfold State.pushWorkspace at live
  obtain ⟨before, after, supported⟩ := (ExecutionState.mapClassical_block_mass_pos_iff state
    (fun entry => (entry.1.pushWorkspace key shape fresh, entry.2)) row).mp live
  exact ⟨before, congrArg Prod.fst after, supported⟩

/-- The actual terminal workspace push carries all original admitted reads through its lift. -/
lemma terminalState_matches {outer : RuntimeCtx .quantum}
    (inputs : Inputs geometry G outer) (source : KnownOrderProblem G) (shapes : List CShape)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State outer Reference ((geometry.model G).HiddenState × H))
    (admitted : PositiveStores state (fun store => inputs.Matches store source)) :
    let transport := Transport.id outer
    let frame := terminalFrameFrom transport rfl shapes
    PositiveStores (terminalStateFrom transport rfl Reference shapes state)
      (fun store => (inputs.lift frame.2.transport).Matches store source) := by
  let property {inner : RuntimeCtx .quantum} (move : Transport outer inner)
      (state : State inner Reference ((geometry.model G).HiddenState × H)) :=
    PositiveStores state (fun store => (inputs.lift move).Matches store source)
  have pushed : ∀ {inner : RuntimeCtx .quantum} (move : Transport outer inner)
      (key : StorageKey) (shape : CShape) (fresh : key ∉ inner.keys)
      (current : State inner Reference ((geometry.model G).HiddenState × H)),
      property move current →
        property (move.underWorkspace key shape fresh) (current.pushWorkspace key shape fresh) :=
    by
      intro inner move key shape fresh current ready row live
      obtain ⟨earlier, placed, supported⟩ := workspace_push_source current key shape fresh row
        live
      have same {readShape : CShape} (read : CInputRef outer readShape) :
          row.1.read ((move.underWorkspace key shape fresh).liftInput read) =
            earlier.1.read (move.liftInput read) := by
        rw [← placed, Transport.liftInput_underWorkspace,
          Store.read_pushWorkspace_underWorkspace]
      have fields := ready earlier supported
      exact ⟨fields.geometry_eq, (congrArg CShape.Value.toNat (same _)).trans fields.order_eq,
        (same _).trans fields.generator_eq, (same _).trans fields.target_eq⟩
  have initial : property (Transport.id outer) state := by
    intro row supported
    have fields := admitted row supported
    simpa only [Inputs.lift, Transport.liftInput_id] using fields
  exact terminalState_allowed (Transport.id outer) rfl Reference property pushed shapes state
    initial

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
