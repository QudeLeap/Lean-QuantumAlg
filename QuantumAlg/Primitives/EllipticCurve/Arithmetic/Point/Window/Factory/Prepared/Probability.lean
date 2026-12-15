/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Record
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Prepared.Probability
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored.Probability
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Preparation.Laws
import all QuantumAlg.Core.Execution.Reference.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Probability
import all QuantumAlg.Core.Execution.Composition.Probability

/-! # Same sampled offset through actual single-bank loading and complete canonical Factory. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared
open Execution ClassicalRoutines.EllipticCurve
noncomputable section

lemma offsetRead_pushOwnedLayout
    (base : RuntimeCtx .quantum) (width scalarWidth baseCount : Nat)
    (empty : base.quantumWires = [])
    (original : Store (classicalCtx base width scalarWidth baseCount)) :
    (original.pushOwnedLayout (bankKey base width scalarWidth baseCount) (layout width).toQuantum
      (classicalCtx base width scalarWidth baseCount).canonicalFreshKey_fresh
      (bank_disjoint base width scalarWidth baseCount empty)).read
        (offsetRead base width scalarWidth baseCount empty) =
      original.read (SmallOrder.Preparation.offsetRead base width scalarWidth baseCount) := by
  let input := SmallOrder.Preparation.offsetRead base width scalarWidth baseCount
  let key := bankKey base width scalarWidth baseCount
  let physical := (layout width).toQuantum
  let fresh := (classicalCtx base width scalarWidth baseCount).canonicalFreshKey_fresh
  let disjoint := bank_disjoint base width scalarWidth baseCount empty
  have reference : offsetRead base width scalarWidth baseCount empty =
      input.underOwnedLayout key physical fresh disjoint :=
    transport_input base width scalarWidth baseCount empty input
  have read := congrArg
    (fun observed : CInputRef (context base width scalarWidth baseCount empty)
        (PointEquality.RawPointShape width) =>
      (original.pushOwnedLayout key physical fresh disjoint).read observed) reference
  exact read.trans
    (Store.read_pushOwnedLayout_underOwnedLayout original key physical fresh disjoint input)

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared
open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma prepareAndLoad_offset_event_mass
    (base : RuntimeCtx .quantum) (width scalarWidth baseCount : Nat)
    (empty : base.quantumWires = []) (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (classicalCtx base width scalarWidth baseCount) Reference
      (services.HiddenState × History))
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) :
    let returned := (prepareAndLoad base width scalarWidth baseCount empty services).execute
      environment Reference state
    (∑ record, if event (record.1.read
        (offsetRead base width scalarWidth baseCount empty)) = true
      then (returned.block record).mass else 0) =
      ∑ record, if event (record.1.read
          (SmallOrder.Preparation.offsetRead base width scalarWidth baseCount)) = true
        then (state.block record).mass else 0 := by
  let initial := classicalCtx base width scalarWidth baseCount
  let physical := layout width
  let key := bankKey base width scalarWidth baseCount
  let fresh := initial.canonicalFreshKey_fresh
  let disjoint := bank_disjoint base width scalarWidth baseCount empty
  let first := Initialization.Prepared.prepare initial width physical key fresh disjoint services
  let owned := Initialization.Prepared.bank initial width physical key fresh disjoint
  let positions := Initialization.Prepared.positions initial width physical key fresh disjoint
  let placement := Initialization.Prepared.placement initial width physical key fresh disjoint
  let x := Initialization.Prepared.input initial width physical key fresh disjoint
    (sourceX base width scalarWidth baseCount)
  let y := Initialization.Prepared.input initial width physical key fresh disjoint
    (sourceY base width scalarWidth baseCount)
  let second := Initialization.Stored.code owned physical positions placement x y services
  have sameOffset (original : Store initial) :
      (original.pushOwnedLayout key physical.toQuantum fresh disjoint).read
          (offsetRead base width scalarWidth baseCount empty) =
        original.read (SmallOrder.Preparation.offsetRead base width scalarWidth baseCount) := by
    exact offsetRead_pushOwnedLayout base width scalarWidth baseCount empty original
  have load := Initialization.Stored.code_store_event_mass owned physical positions
    placement (Initialization.Prepared.sameWires initial width physical key fresh disjoint
      (classicalEmpty base width scalarWidth baseCount empty)) x y services environment Reference
    (first.execute environment Reference state)
    (fun store => event (store.read (offsetRead base width scalarWidth baseCount empty)))
  have allocation := Initialization.Prepared.prepare_store_event_mass initial
    width physical key fresh disjoint services environment Reference state
    (fun store => event (store.read (offsetRead base width scalarWidth baseCount empty)))
  dsimp only
  rw [← ExecutionState.mapClassical_block_mass]
  change ((((first.seq second).execute environment Reference state).mapClassical
    (fun entry => event (entry.1.read
      (offsetRead base width scalarWidth baseCount empty)))).block true).mass = _
  rw [Circuit.execute_seq]
  dsimp only [State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances]
  change (((second.execute environment Reference
    (first.execute environment Reference state)).mapClassical
      (fun entry => event (entry.1.read
        (offsetRead base width scalarWidth baseCount empty)))).block true).mass = _
  rw [ExecutionState.mapClassical_block_mass]
  refine load.trans ?_
  dsimp only at allocation
  simp only [first, sameOffset] at allocation ⊢
  exact allocation

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared
open Execution EncodedBit ClassicalRoutines.EllipticCurve
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma canonical_code_large_offset_event_mass
    (width scalarWidth : Nat) (services : ClassicalOracleModel)
    (witness : Input.Witness width scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Input.Context.pre .quantum width scalarWidth) Reference
      (services.HiddenState × History))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum width scalarWidth)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (event : CShape.Value (PointEquality.RawPointShape width) → Bool) :
    let base := Input.Context.pre .quantum width scalarWidth
    let count := SmallOrder.Preparation.windowBaseCount scalarWidth
    let empty := Input.Context.quantumWires .quantum width scalarWidth
    let actual := code base width scalarWidth count empty services
      (Input.Context.reference .quantum width scalarWidth)
    let returned := actual.execute environment Reference state
    (∑ record, if event (record.1.read (offsetRead base width scalarWidth count empty)) = true
      then (returned.block record).mass else 0) =
      state.mass * (((ModuloSamplerProbe.moduloPMF (2 ^ scalarWidth)
        (witness.instanceData.subgroupOrder - 1)
        (by have := witness.instanceData.subgroupOrder_prime.two_le; omega)
        (by have := witness.order_le_capacity; omega)).map
          (fun index => event (OffsetPoint.Runtime.Preparation.rawOffset witness
            (1 + index.val)))) true).toReal := by
  let base := Input.Context.pre .quantum width scalarWidth
  let input := Input.Context.reference .quantum width scalarWidth
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let empty := Input.Context.quantumWires .quantum width scalarWidth
  let first := SmallOrder.Preparation.code (model := StoredWordInput.model services) count input
  let second := prepareAndLoad base width scalarWidth count empty services
  let law :=
    SmallOrder.Preparation.offsetEventLaw
      width scalarWidth witness event
  have retained := prepareAndLoad_offset_event_mass base width scalarWidth count empty services
    environment Reference (first.execute environment Reference state) event
  have sampledEvent :=
    SmallOrder.Preparation.canonical_large_offset_event_mass
      width scalarWidth services witness environment Reference
      state validInput large event
  have sequenceEvent := Circuit.execute_seq_store_event_mass first second
    environment Reference state
    (fun store => event (store.read (offsetRead base width scalarWidth count empty)))
  dsimp only
  change (∑ record, if event (record.1.read
      (offsetRead base width scalarWidth count empty)) = true
    then (((first.seq second).execute environment Reference state).block record).mass else 0) =
      state.mass * (law true).toReal
  refine sequenceEvent.trans ?_
  refine retained.trans ?_
  dsimp only [SmallOrder.Preparation.canonicalRun, SmallOrder.Preparation.run] at sampledEvent
  simp only [first, base, input, count, law] at sampledEvent ⊢
  exact sampledEvent

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
