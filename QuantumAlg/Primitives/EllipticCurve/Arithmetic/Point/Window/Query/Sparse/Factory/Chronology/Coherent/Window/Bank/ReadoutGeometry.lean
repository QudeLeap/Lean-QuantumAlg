/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ScopedReadout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed

/-! # The original table and feedback exits carry the same measured arithmetic successor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def scoped_lexical_readout_geometry
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (first last : List CShape)
    (services : ClassicalOracleModel) (Reference : Register)
    (scope :
      let table := (terminalFrameFrom (Transport.id ctx) rfl first).1
      let feedback := (terminalFrameFrom (Transport.id table) rfl last).1
      ctx.register.prod Reference = feedback.register.prod Reference) :=
  let table := terminalFrameFrom (Transport.id ctx) rfl first
  let feedback := terminalFrameFrom (Transport.id table.1) rfl last
  let castExact (basis : (ctx.register.prod Reference).Index) :=
    same_wire_workspace_basis services Reference first last basis scope
  readout_geometry_across_scope_cast ports table.2.transport table.2.layoutWires
    feedback.2.transport feedback.2.layoutWires Reference scope castExact

private def scoped_bank_readout_geometry
    {ctx : RuntimeCtx .quantum} {total capacity high low : Nat}
    (ports : Ports ctx total (seedActiveWidth high low))
    (services : ClassicalOracleModel) (Reference : Register)
    (scope : ctx.register.prod Reference =
      (sparseSeededContext ctx capacity high low).register.prod Reference) :=
  scoped_lexical_readout_geometry ports (Outer.tableShapes capacity (2 ^ (high + low + 1)))
    (Sampling.Storage.shapes (.shared capacity) (2 ^ low)) services Reference scope

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
