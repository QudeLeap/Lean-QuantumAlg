/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Core.Execution.Circuit.Allocation

/-! # Complete original Sparse Call resident and auxiliary space -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace SpaceResources
noncomputable section
open Execution
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (physical : Parameters params capacity ctx)

lemma code_resident (kind : Kind) (path : (physical.code (services := services) kind).Path) :
    (physical.code (services := services) kind).peakResidentSpace path = ctx.residentSpace :=
  Circuit.fixed_peakResidentSpace (physical.code kind) path

lemma code_auxiliary (kind : Kind) (path : (physical.code (services := services) kind).Path) :
    (physical.code (services := services) kind).peakAuxiliarySpace path = ctx.auxiliarySpace :=
  Circuit.fixed_peakAuxiliarySpace (physical.code kind) path
end
end SpaceResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
