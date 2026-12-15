/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Prepared

/-!
# One Window bank after the same paid classical preparation

The actual G5 result supplies both original tables and one sampled offset.
One canonical Window preparation and the existing paid coordinate loader
consume those same returned cells. The intrinsic arithmetic width remains
separate from this physical field capacity. No second seed is inserted before
the fixed point chronology performs its own original seed operation.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

abbrev classicalCtx (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat) :=
  SmallOrder.Preparation.post base w scalarWidth baseCount

/-- The actual retained classical prefix preserves the caller's full quantum layout. -/
lemma classicalCtx_quantumWires (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat) :
    (classicalCtx base w scalarWidth baseCount).quantumWires = base.quantumWires :=
  (RetainedCells.context_quantumWires
    (OffsetPoint.Runtime.resultCtx (SmallOrder.Prefix.post base scalarWidth) w)
    (WindowTables.Outer.sharedShapes w (2 * (baseCount + 1)))).trans
      (SmallOrder.Prefix.post_quantumWires base scalarWidth)

variable (base : RuntimeCtx .quantum) (w scalarWidth baseCount : Nat)
  (empty : base.quantumWires = [])

abbrev classicalEmpty : (classicalCtx base w scalarWidth baseCount).quantumWires = [] :=
  (classicalCtx_quantumWires base w scalarWidth baseCount).trans empty

abbrev bankKey : StorageKey := (classicalCtx base w scalarWidth baseCount).canonicalFreshKey

/-- The complete physical bank uses exactly the Window's canonical wire identities. -/
abbrev layout := QubitLayout.canonical (Window.encoding w).width

include empty in
lemma bank_disjoint :
    List.Disjoint (layout w).toQuantum.identities
      (classicalCtx base w scalarWidth baseCount).physicalIdx := by
  rw [RuntimeCtx.physicalIdx_eq_map_quantumWires,
    classicalEmpty base w scalarWidth baseCount empty, List.map_nil]
  exact List.disjoint_nil_right _

/-- The same returned G5 context followed by one actual owned Window bank. -/
abbrev context := (classicalCtx base w scalarWidth baseCount).addOwnedLayout
  (bankKey base w scalarWidth baseCount) (layout w).toQuantum
  (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
  (bank_disjoint base w scalarWidth baseCount empty)

/-- These are the two real coordinate projections of the one returned raw-offset cell. -/
def sourceX : CInputRef (classicalCtx base w scalarWidth baseCount) (.unsignedWord w) :=
  .first (.second (SmallOrder.Preparation.offsetRead base w scalarWidth baseCount))

/-- Y is the other coordinate of that same actual returned offset point. -/
def sourceY : CInputRef (classicalCtx base w scalarWidth baseCount) (.unsignedWord w) :=
  .second (.second (SmallOrder.Preparation.offsetRead base w scalarWidth baseCount))

/-- The existing initializer performs the single preparation and real paid two-word load. -/
def prepareAndLoad (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) (classicalCtx base w scalarWidth baseCount)
      (context base w scalarWidth baseCount empty) :=
  Initialization.Prepared.code (classicalCtx base w scalarWidth baseCount) w (layout w)
    (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)
    (sourceX base w scalarWidth baseCount) (sourceY base w scalarWidth baseCount) services

/-- The complete program consumes its own paid G5 output without resampling or new tables. -/
def code (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w scalarWidth)) :
    Circuit (StoredWordInput.model services) base (context base w scalarWidth baseCount empty) :=
  (SmallOrder.Preparation.code (model := StoredWordInput.model services) baseCount input).seq
    (prepareAndLoad base w scalarWidth baseCount empty services)

/-- The same one newly prepared owned entry remains available to queries and complete resets. -/
def bank : OwnedBank (context base w scalarWidth baseCount empty) :=
  Initialization.Prepared.bank (classicalCtx base w scalarWidth baseCount) w (layout w)
    (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)

/-- Every original returned storage leaf retains its exact key under the one owned entry. -/
def transport : ClassicalWorkspace.Transport (classicalCtx base w scalarWidth baseCount)
    (context base w scalarWidth baseCount empty) where
  liftStorage ref := ref.underOwnedLayout (bankKey base w scalarWidth baseCount)
    (layout w).toQuantum (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)
  liftStorage_key _ := rfl
  liftStorage_role _ := rfl

/-- The original actual signed table cells are structurally lifted through the same bank. -/
def tableFrame : WindowTables.Outer.Frame (context base w scalarWidth baseCount empty)
    w (2 * (baseCount + 1)) :=
  (SmallOrder.Preparation.tableFrame base w scalarWidth baseCount).transport
    (transport base w scalarWidth baseCount empty)

/-- The actual sampled raw offset remains in its original paid returned cell. -/
def offsetRead : CInputRef (context base w scalarWidth baseCount empty)
    (PointEquality.RawPointShape w) :=
  (transport base w scalarWidth baseCount empty).liftInput
    (SmallOrder.Preparation.offsetRead base w scalarWidth baseCount)

/-- Every original caller input survives the paid prefix and that single physical allocation. -/
def originalInput {shape : CShape} (input : CInputRef base shape) :
    CInputRef (context base w scalarWidth baseCount empty) shape :=
  (transport base w scalarWidth baseCount empty).liftInput
    (SmallOrder.Preparation.originalInput baseCount input)

/-- Complete ordered canonical wires identify the very same actual physical bank. -/
lemma sameWires :
    (layout w).toQuantum.wires =
      (context base w scalarWidth baseCount empty).quantumLayout.wires :=
  Initialization.Prepared.sameWires (classicalCtx base w scalarWidth baseCount) w (layout w)
    (bankKey base w scalarWidth baseCount)
    (classicalCtx base w scalarWidth baseCount).canonicalFreshKey_fresh
    (bank_disjoint base w scalarWidth baseCount empty)
    (classicalEmpty base w scalarWidth baseCount empty)

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
