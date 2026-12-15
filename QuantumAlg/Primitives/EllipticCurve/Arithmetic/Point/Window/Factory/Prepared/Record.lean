/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Core.Execution.Preparation.Source
import all QuantumAlg.Core.Execution.Owned.ClassicalInputs.Map
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence

/-!
# The single Window initializer retains its actual G5 source

The paid coordinate loader preserves its entire incoming Store. Each positive
output therefore retains the reads of one actual positive G5 output through
the single owned allocation, with all service labels and histories present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma load_supported_store {ctx : RuntimeCtx .quantum} {w : Nat}
    (physical : QubitLayout (Window.encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (owned : OwnedBank ctx) (positions : Fin (w + w) ↪ Fin owned.count)
    (placement : ∀ index, physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      owned.layout.wire (positions index))
    (x y : CInputRef ctx (.unsignedWord w)) (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) (property : Store ctx → Prop)
    (supported : ∀ original, 0 < (state.block original).mass → property original.1)
    (returned)
    (positive : 0 < (((Initialization.Stored.code owned physical positions placement
      x y services).execute environment Reference state).block returned).mass) :
    property returned.1 := by
  obtain ⟨path, actual⟩ := Initialization.Stored.code_execute owned physical positions placement
    same x y services environment
  rw [actual Reference state] at positive
  obtain ⟨original, sameLabel, sourcePositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ returned).mp positive
  have stores : original.1 = returned.1 := congrArg Prod.fst sameLabel
  rw [← stores]
  apply supported original
  simpa only [ExecutionState.applyUnitary_block_mass] using sourcePositive

private lemma initializer_supported_read (initial : RuntimeCtx .quantum) (w : Nat)
    (physical : QubitLayout (Window.encoding w).width) (key : StorageKey)
    (fresh : key ∉ initial.keys)
    (disjoint : List.Disjoint physical.toQuantum.identities initial.physicalIdx)
    (empty : initial.quantumWires = [])
    (x y : CInputRef initial (.unsignedWord w)) (services : ClassicalOracleModel)
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State initial Reference (services.HiddenState × History))
    (returned)
    (positive : 0 < (((Initialization.Prepared.code initial w physical key fresh disjoint
      x y services).execute environment Reference state).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef initial shape),
        returned.1.read (observed.underOwnedLayout key physical.toQuantum fresh disjoint) =
          original.1.read observed := by
  let first := Initialization.Prepared.prepare initial w physical key fresh disjoint services
  let owned := Initialization.Prepared.bank initial w physical key fresh disjoint
  let positions := Initialization.Prepared.positions initial w physical key fresh disjoint
  let placement := Initialization.Prepared.placement initial w physical key fresh disjoint
  let liftedX := Initialization.Prepared.input initial w physical key fresh disjoint x
  let liftedY := Initialization.Prepared.input initial w physical key fresh disjoint y
  let second := Initialization.Stored.code owned physical positions placement
    liftedX liftedY services
  let property : Store (initial.addOwnedLayout key physical.toQuantum fresh disjoint) → Prop :=
    fun output => ∃ original, 0 < (state.block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef initial shape),
        output.read (observed.underOwnedLayout key physical.toQuantum fresh disjoint) =
          original.1.read observed
  change property returned.1
  apply Circuit.supported_store_seq environment first second Reference state property _ returned
    positive
  intro nested supported
  apply load_supported_store physical
    (Initialization.Prepared.sameWires initial w physical key fresh disjoint empty)
    owned positions placement liftedX liftedY services environment Reference
    (first.execute environment Reference state) property _ nested supported
  intro prepared preparedPositive
  obtain ⟨original, sourcePositive, sameLabel⟩ := Circuit.prepareZero_supported_source key
    physical.toQuantum fresh disjoint environment Reference state prepared preparedPositive
  refine ⟨original, sourcePositive, ?_⟩
  intro shape observed
  have stores := congrArg Prod.fst sameLabel
  rw [← stores]
  exact Store.read_pushOwnedLayout_underOwnedLayout original.1 key physical.toQuantum fresh disjoint
    observed

variable (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The table-frame transport is exactly the real owned-layout lift on every input constructor. -/
lemma transport_input {shape : CShape}
    (input : CInputRef (classicalCtx base w scalarWidth baseCount) shape) :
    (transport base w scalarWidth baseCount empty).liftInput input =
      input.underOwnedLayout (bankKey base w scalarWidth baseCount) (layout w).toQuantum
        (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
        (bank_disjoint base w scalarWidth baseCount empty) := by
  exact CInputRef.input_mapStorage_underOwnedLayout input _ _ _ _

/-- Every actual initialized output retains reads from one positive block of that same G5 run. -/
lemma code_supported_read (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (returned)
    (positive : 0 < (((code base w scalarWidth baseCount empty services input).execute
      environment Reference state).block returned).mass) :
    ∃ original, 0 < (((SmallOrder.Preparation.code (model := StoredWordInput.model services)
      baseCount input).execute environment Reference state).block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef (classicalCtx base w scalarWidth baseCount) shape),
        returned.1.read ((transport base w scalarWidth baseCount empty).liftInput observed) =
          original.1.read observed := by
  let first := SmallOrder.Preparation.code (model := StoredWordInput.model services) baseCount input
  let second := prepareAndLoad base w scalarWidth baseCount empty services
  let property : Store (context base w scalarWidth baseCount empty) → Prop := fun output =>
    ∃ original, 0 < ((first.execute environment Reference state).block original).mass ∧
      ∀ {shape : CShape} (observed : CInputRef (classicalCtx base w scalarWidth baseCount) shape),
        output.read ((transport base w scalarWidth baseCount empty).liftInput observed) =
          original.1.read observed
  change property returned.1
  apply Circuit.supported_store_seq environment first second Reference state property _ returned
    positive
  intro nested supported
  obtain ⟨original, sourcePositive, reads⟩ := initializer_supported_read
    (classicalCtx base w scalarWidth baseCount) w (layout w) (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)
    (classicalEmpty base w scalarWidth baseCount empty)
    (sourceX base w scalarWidth baseCount) (sourceY base w scalarWidth baseCount) services
    environment Reference (first.execute environment Reference state) nested supported
  refine ⟨original, sourcePositive, ?_⟩
  intro shape observed
  rw [transport_input]
  exact reads observed

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
