/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.PlacedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.PreparedLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ScopeBasis

/-! # A canonical outer point label reaches the identical encoded word inside both scopes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
  {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)

private def bank_source_basis (Reference : Register) (raw : Raw capacity)
    (reference : Reference.Index) : (outer.register.prod Reference).Index :=
  (rawPointBasis (capacity := capacity) (ctx := outer) bank.same raw, reference)

private def bank_source_basis_lift (services : ClassicalOracleModel) (Reference : Register)
    (raw : Raw capacity) (reference : Reference.Index)
    (scope : outer.register.prod Reference =
      (sparseSeededContext outer capacity high low).register.prod Reference) :=
  let first := Outer.tableShapes capacity (2 ^ (high + low + 1))
  let last := Sampling.Storage.shapes (.shared capacity) (2 ^ low)
  let original := bank_source_basis bank Reference raw reference
  let placed := two_scope_basis_cast (model := Call.Control.model services) Reference first
    last original scope
  let exactBasis := (bank_shifted_point_basis bank Reference bank.same raw reference).down
  PLift.up (placed.trans exactBasis)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
