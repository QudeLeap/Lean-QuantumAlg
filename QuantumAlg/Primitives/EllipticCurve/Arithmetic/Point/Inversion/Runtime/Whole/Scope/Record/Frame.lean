/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Scope.Children.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Record.Frame

/-!
# Complete input preservation through preparation and paid EEA dispatch

The actual preparation feeds the same fixed child-record family. Every child,
the dispatch cleanup, and the real workspace exits retain the complete source
read. This statement applies to every Store and both directions, independently
of any numerical modulus support.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole.Scope

noncomputable section

open Execution EncodedBit ClassicalRoutines

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {w : Nat}

/-- The actual preparation-dispatch record preserves the full original source value. -/
lemma preparedRecord_input (role : FoldPlacement.Role) (backwards : Bool)
    (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)
    (separate : Constants.Separate refs) (scratchInput : scratch.key ∉ refs.input.storageKeys)
    (store : Store ctx) :
    (preparedRecord (services := services) role backwards sameWires refs scratch store).1.read
      refs.input = store.read refs.input := by
  let before := Constants.prepareStep (model := StoredBits.model services) refs store true
  have dispatched := CounterDispatch.Scope.record_read w refs.input
    (arms (services := services) role backwards sameWires refs scratch)
    (originalFramedRecords (services := services) role backwards sameWires refs scratch)
    refs.input (fun index current => originalFramedRecords_read (services := services)
      role backwards sameWires refs scratch index current refs.input
      separate.input_avoids_half separate.input_avoids_plus scratchInput) before.1
  have prepared := Constants.prepare_input (model := StoredBits.model services)
    refs separate store true
  unfold preparedRecord
  rw [Circuit.sequenceStoreRecord_store]
  exact dispatched.trans prepared

end

end Inversion.Runtime.Whole.Scope

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
