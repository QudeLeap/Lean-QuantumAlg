/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Initialization.Source
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame

/-!
# Quantum preparation after the same paid classical preparation

Only the two fresh owned quantum entries are added to the actual returned
classical context. The existing tables, sampled offset and original inputs
are lifted structurally; no second table allocation or sampling is performed.
The constructor depends only on capacities and actual input references.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

abbrev classicalCtx (base : RuntimeCtx .quantum) (w capacity baseCount : Nat) :=
  SmallOrder.Preparation.post base w capacity baseCount

/-- The same paid prefix and retained tables add no physical quantum system. -/
lemma classicalCtx_quantumWires (base : RuntimeCtx .quantum) (w capacity baseCount : Nat) :
    (classicalCtx base w capacity baseCount).quantumWires = base.quantumWires :=
  (RetainedCells.context_quantumWires
    (OffsetPoint.Runtime.resultCtx (SmallOrder.Prefix.post base capacity) w)
    (WindowTables.Outer.sharedShapes w (2 * (baseCount + 1)))).trans
      (SmallOrder.Prefix.post_quantumWires base capacity)

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

abbrev classicalEmpty : (classicalCtx base w capacity baseCount).quantumWires = [] :=
  (classicalCtx_quantumWires base w capacity baseCount).trans empty

abbrev windowKey : StorageKey := (classicalCtx base w capacity baseCount).canonicalFreshKey

abbrev windowCtx := Initialization.windowCtx (classicalCtx base w capacity baseCount) w
  (classicalEmpty base w capacity baseCount empty) (windowKey base w capacity baseCount)
  (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh

abbrev prefixKey : StorageKey := (windowCtx base w capacity baseCount empty).canonicalFreshKey

/-- The original returned classical cells followed by exactly two new owned banks. -/
abbrev context := Initialization.completeCtx (classicalCtx base w capacity baseCount) w
  (classicalEmpty base w capacity baseCount empty) (windowKey base w capacity baseCount)
  (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
  (prefixKey base w capacity baseCount empty)
  (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh

/-- Only the actual two quantum preparations follow the already paid classical work. -/
def prepareBank (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) (classicalCtx base w capacity baseCount)
      (context base w capacity baseCount empty) :=
  Initialization.code (classicalCtx base w capacity baseCount) w
    (classicalEmpty base w capacity baseCount empty) (windowKey base w capacity baseCount)
    (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
    (prefixKey base w capacity baseCount empty)
    (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh services

/-- The same classical preparation returns the Store consumed by these physical preparations. -/
def code (services : ClassicalOracleModel)
    (input : CInputRef base (ClassicalRoutines.EllipticCurve.Input.shape w capacity)) :
    Circuit (StoredWordInput.model services) base (context base w capacity baseCount empty) :=
  (SmallOrder.Preparation.code (model := StoredWordInput.model services) baseCount input).seq
    (prepareBank base w capacity baseCount empty services)

/-- Lift every original returned storage cell through the two actual owned entries. -/
def transport : ClassicalWorkspace.Transport (classicalCtx base w capacity baseCount)
    (context base w capacity baseCount empty) where
  liftStorage ref :=
    let first := ref.underOwnedLayout (windowKey base w capacity baseCount)
      (Initialization.windowLayout w).toQuantum
      (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
      (Initialization.window_disjoint _ w (classicalEmpty base w capacity baseCount empty))
    first.underOwnedLayout (prefixKey base w capacity baseCount empty)
        (RuntimeBank.Prepared.layout w)
        (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh
        (Initialization.prefix_disjoint _ w (classicalEmpty base w capacity baseCount empty)
          (windowKey base w capacity baseCount)
          (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh)
  liftStorage_key _ := rfl
  liftStorage_role _ := rfl

/-- This is the same ten-cell table frame, with unchanged keys and ownership. -/
def tableFrame : WindowTables.Outer.Frame (context base w capacity baseCount empty)
    w (2 * (baseCount + 1)) :=
  (SmallOrder.Preparation.tableFrame base w capacity baseCount).transport
    (transport base w capacity baseCount empty)

/-- The sampled point is read from its original returned cell under the two owned entries. -/
def offsetRead : CInputRef (context base w capacity baseCount empty)
    (PointEquality.RawPointShape w) :=
  (transport base w capacity baseCount empty).liftInput
    (SmallOrder.Preparation.offsetRead base w capacity baseCount)

/-- Original input constructors and leaves survive both classical and quantum preparation. -/
def originalInput {shape : CShape} (input : CInputRef base shape) :
    CInputRef (context base w capacity baseCount empty) shape :=
  (transport base w capacity baseCount empty).liftInput
    (SmallOrder.Preparation.originalInput baseCount input)

/-- The actual complete bank has the shared runtime prefix followed by the original Window. -/
lemma complete_wires :
    (QubitLayout.canonical (prefixEncoding w).width).toQuantum.wires =
      (context base w capacity baseCount empty).quantumLayout.wires :=
  Initialization.complete_wires _ w (classicalEmpty base w capacity baseCount empty)
    (windowKey base w capacity baseCount)
    (classicalCtx base w capacity baseCount).canonicalFreshKey_fresh
    (prefixKey base w capacity baseCount empty)
    (windowCtx base w capacity baseCount empty).canonicalFreshKey_fresh

end
end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
