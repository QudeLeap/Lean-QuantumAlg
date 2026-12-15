/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Seed.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Seed.Program

/-!
# Paid resident initialization and one actual stored-modulus scope

The seed consumes the original modulus after the same sampled coordinates
have been loaded. The supplied fixed body runs between the two real paid
modulus loaders. Neither a value-dependent Circuit nor a second table or
quantum-bank preparation is introduced.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Seed

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = []) (services : ClassicalOracleModel)
  (input : CInputRef base (Input.shape w capacity))

/-- Four actual paid classical copies drive the original resident seed on the retained Window. -/
def code : Circuit (StoredWordInput.model services)
    (context base w capacity baseCount empty) (context base w capacity baseCount empty) :=
  RuntimeSeed.code w (Load.windowBank base w capacity baseCount empty)
    (Initialization.windowLayout w) (window_wires base w capacity baseCount empty)
    (modulusRead base w capacity baseCount empty input)

/-- The same actual preparation, coordinate loading and resident seed run in chronological order. -/
def withCoordinates : Circuit (StoredWordInput.model services)
    base (context base w capacity baseCount empty) :=
  (Load.withCoordinates base w capacity baseCount empty services input).seq
    (code base w capacity baseCount empty services input)

/-- This is the first real modulus load inside the one fresh lexical scratch context. -/
def load : Circuit (StoredWordInput.model services)
    (scratchCtx base w capacity baseCount empty) (scratchCtx base w capacity baseCount empty) :=
  StoredWordScope.load (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh

/-- The body is fixed syntax within the actual charged load, scratch and unload scope. -/
def scope (body : Circuit (StoredWordInput.model services)
    (scratchCtx base w capacity baseCount empty) (scratchCtx base w capacity baseCount empty)) :
    Circuit (StoredWordInput.model services)
      (context base w capacity baseCount empty) (context base w capacity baseCount empty) :=
  StoredWordScope.hybridCode (QubitLayout.canonical (prefixEncoding w).width)
    (complete_wires base w capacity baseCount empty) (modulusWord w)
    (modulusRead base w capacity baseCount empty input)
    (scratchKey base w capacity baseCount empty)
    (context base w capacity baseCount empty).canonicalFreshKey_fresh body

/-- One full physical preparation and paid seed precede the same actual modulus lifetime. -/
def withScope (body : Circuit (StoredWordInput.model services)
    (scratchCtx base w capacity baseCount empty) (scratchCtx base w capacity baseCount empty)) :
    Circuit (StoredWordInput.model services)
      base (context base w capacity baseCount empty) :=
  (withCoordinates base w capacity baseCount empty services input).seq
    (scope base w capacity baseCount empty services input body)

end
end Factory.Prepared.Seed
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
