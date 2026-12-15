/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Resources

/-! # The two classical input copies and the selected single-qubit writes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Factory

noncomputable section

open Execution EncodedBit

private abbrev loaderCopyEvent (services : ClassicalOracleModel) :
    Resource.Event (StoredWordInput.model services) :=
  Resource.Event.classicalOperation (model := StoredWordInput.model services) (.bit .copy)

private abbrev loaderXEvent (services : ClassicalOracleModel) :
    Resource.Event (StoredWordInput.model services) :=
  Resource.Event.gate (model := StoredWordInput.model services)
    AlgorithmGate.Coordinate.singleQubit

private def loaderEventPool (services : ClassicalOracleModel) (copies gates : Nat) :
    ResourcePool (StoredWordInput.model services) :=
  copies • ResourcePool.singleton (loaderCopyEvent services) +
    gates • ResourcePool.singleton (loaderXEvent services)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Factory
