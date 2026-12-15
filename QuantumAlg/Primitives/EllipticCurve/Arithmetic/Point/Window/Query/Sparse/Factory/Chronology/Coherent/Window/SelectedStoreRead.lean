/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Store

/-! # The selected closed-shape value is read from its actual Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

private def selected_store_read {kind : ProblemKind} {ctx : RuntimeCtx kind} {shape : CShape}
    (ref : CInputRef ctx shape) :=
  fun store => @Store.read kind ctx shape store ref

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
