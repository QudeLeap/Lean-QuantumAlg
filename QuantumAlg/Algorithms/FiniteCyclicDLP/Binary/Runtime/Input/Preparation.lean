/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Core.Execution.Preparation.Source
import all QuantumAlg.Core.Execution.State.Support

/-! # The actual initialized bank and readout allocation keep the supplied input fiber -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

private def PositiveStores {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H : Type} [Fintype H] (state : State ctx Reference H)
    (property : Store ctx → Prop) : Prop :=
  ∀ row, 0 < (state.block row).mass → property row.1

private lemma positiveStores_seq {model : ExecutionModel} {ctx mid post : RuntimeCtx model.kind}
    (first : Circuit model ctx mid) (next : Circuit model mid post)
    (environment : model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H)) (property : Store post → Prop)
    (after : PositiveStores (next.execute environment Reference
      (first.execute environment Reference state)) property) :
    PositiveStores ((first.seq next).execute environment Reference state) property := by
  rw [Circuit.execute_seq]
  exact State.supported_store_mapHistory _ _ property after

private lemma positiveStores_retain {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (environment : model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H))
    (property : Store (ctx.addRetained key shape fresh) → Prop)
    (prior : PositiveStores state (fun store => property (store.pushRetained key shape fresh))) :
    PositiveStores ((Circuit.retain (model := model) ctx key shape fresh).execute
      environment Reference state) property := by
  intro row live
  let push := fun original : Store ctx × (model.HiddenState × H) =>
    (original.1.pushRetained key shape fresh, (original.2.1, (original.2.2, ())))
  have actual : (Circuit.retain (model := model) ctx key shape fresh).execute
      environment Reference state = state.mapClassical push :=
    Circuit.execute_retain environment state key shape fresh
  rw [actual] at live
  obtain ⟨original, reverse, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state push row).mp live
  exact (congrArg Prod.fst reverse) ▸ prior original supported

private lemma positiveStores_measurementCells {model : ExecutionModel}
    (ctx : RuntimeCtx model.kind) (dimension : ℕ+) (length : Nat)
    (environment : model.Environment) {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference (model.HiddenState × H))
    (property : Store (MeasurementCells.context ctx dimension length) → Prop)
    (initial : PositiveStores state (fun store =>
      property (MeasurementCells.pushStore dimension length store))) :
    PositiveStores ((MeasurementCells.allocate (model := model) ctx dimension length).execute
      environment Reference state) property := by
  induction length with
  | zero =>
    intro row live
    change 0 < (((Circuit.id (model := model) (allowAllocation := true) ctx).execute
      environment Reference state).block row).mass at live
    rcases row with ⟨store, hidden, history, ⟨⟩⟩
    rw [Circuit.execute_id_block environment state store hidden history] at live
    exact initial (store, (hidden, history)) live
  | succ length ih =>
    let inner := MeasurementCells.context ctx dimension length
    let key := inner.canonicalFreshKey
    let earlier := MeasurementCells.allocate (model := model) ctx dimension length
    let retain := Circuit.retain (model := model) inner key (.finite dimension)
      inner.canonicalFreshKey_fresh
    exact positiveStores_seq earlier retain environment state property
      (positiveStores_retain key _ _ environment (earlier.execute environment Reference state)
        property (ih (fun store => property (store.pushRetained key _ _)) initial))

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (source : KnownOrderProblem G) (environment : (geometry.model G).Environment)

/-- Every actual positive block after physical preparation has the matched original three values. -/
lemma prepareBank_matches {Reference : Register} {H : Type} [Fintype H]
    (state : State (inputContext geometry G) Reference ((geometry.model G).HiddenState × H))
    (initial : PositiveStores state (fun store => (inputRefs geometry G).Matches store source)) :
    PositiveStores ((prepareBank geometry G).execute environment Reference state)
      (fun store => (bankInputs geometry G).Matches store source) := by
  intro row live
  obtain ⟨original, supported, relation⟩ := Circuit.prepareZero_supported_source
    (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) (operations := BitWord.model)
    (services := ClassicalFiniteGroupOracle.model G) ⟨3⟩ geometry.layout
    (bankFresh geometry G) (bankDisjoint geometry G) environment Reference state row live
  have supplied := initial original supported
  have same {shape : CShape} (read : CInputRef (inputContext geometry G) shape) :
      row.1.read (read.underOwnedLayout ⟨3⟩ geometry.layout (bankFresh geometry G)
        (bankDisjoint geometry G)) = original.1.read read := by
    rw [← congrArg Prod.fst relation]
    exact Store.read_pushOwnedLayout_underOwnedLayout _ _ _ _ _ _
  exact ⟨supplied.geometry_eq, (congrArg CShape.Value.toNat (same _)).trans supplied.order_eq,
    (same _).trans supplied.generator_eq, (same _).trans supplied.target_eq⟩

/-- The real readout and reset allocations maintain the borrowed triple on every live block. -/
lemma allocateReadouts_matches (capacity : Nat) {Reference : Register} {H : Type} [Fintype H]
    (state : State (bankContext geometry G) Reference ((geometry.model G).HiddenState × H))
    (initial : PositiveStores state (fun store => (bankInputs geometry G).Matches store source)) :
    PositiveStores ((allocateReadouts geometry G capacity).execute environment Reference state)
      (fun store => (readoutInputs geometry G capacity).Matches store source) := by
  let bank := bankContext geometry G
  let amount := measurements geometry capacity
  let key := scratchKey geometry G capacity
  let allocate := MeasurementCells.allocate (model := geometry.model G) bank 2 amount
  let scratch := Circuit.retain (model := geometry.model G) (samplesContext geometry G capacity)
    key (.finite 2) (scratchFresh geometry G capacity)
  let property := fun store => (readoutInputs geometry G capacity).Matches store source
  apply positiveStores_seq allocate scratch environment state property
  apply positiveStores_retain key (.finite 2) (scratchFresh geometry G capacity) environment
  apply positiveStores_measurementCells
  intro row live
  have supplied := initial row live
  have same {shape : CShape} (read : CInputRef bank shape) :
      ((MeasurementCells.pushStore 2 amount row.1).pushRetained key (.finite 2)
        (scratchFresh geometry G capacity)).read (liftThroughReadouts geometry G capacity read) =
      row.1.read read := by
    unfold liftThroughReadouts
    rw [Store.read_pushRetained_underRetained, MeasurementCells.read_pushStore_liftInput]
  exact ⟨supplied.geometry_eq, (congrArg CShape.Value.toNat (same _)).trans supplied.order_eq,
    (same _).trans supplied.generator_eq, (same _).trans supplied.target_eq⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
