/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Fixed.Scoped.Equivalence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control

/-! # Attach the exact fixed query comparison at the nominal sparse query boundary -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Window.Query.Sparse.Inputs

open Execution EncodedBit EncodedBit.WindowLookup

noncomputable section

variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (source : Inputs capacity ctx) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity) (occurrence : Fin 6)

/-- The old literal query consumes the exact nominal stored parameters and native body. -/
lemma code_eq_inserted :
    source.code params within (services := services) occurrence =
      (source.parameters occurrence).insertedCircuit (services := services)
        (source.body params within occurrence) :=
  rfl

variable (bank : OwnedBank ctx)
  (wires : (source.parameters occurrence).physical.toQuantum.wires = bank.layout.wires)
  (parityRoles : ∀ index, (source.parity index).role = .workspace)
  (parityDistinct : Function.Injective (fun index => (source.parity index).key))
  (outputDistinct : Function.Injective (fun index => (source.output index).key))
  (outputSeparate : ∀ index, (source.output index).key ≠ source.mask.key)
  (environment : (Call.Control.model services).Environment)

/-- A query's measured label can be projected away after preserving its full Store and matrix. -/
lemma scoped_sameQueryStore :
    Circuit.SameOutcomes environment
      (left := RuntimeTable.FixedInsertion.Word.selected (services := services)
        (source.parameters occurrence) bank wires parityRoles parityDistinct outputDistinct
          outputSeparate
        (source.body params within occurrence))
      (right := source.code params within (services := services) occurrence) (fun _ => ())
        (fun _ => ()) := by
  rw [source.code_eq_inserted params within occurrence]
  exact RuntimeTable.FixedInsertion.selected_sameStore (source.parameters occurrence)
    bank wires parityRoles parityDistinct outputDistinct outputSeparate
    (encoding_surjective capacity) (source.body params within occurrence) environment

end

end Window.Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
