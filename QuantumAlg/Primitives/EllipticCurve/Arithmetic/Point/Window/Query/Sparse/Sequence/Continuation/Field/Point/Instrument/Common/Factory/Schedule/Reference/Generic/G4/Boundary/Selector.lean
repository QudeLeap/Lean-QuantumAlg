/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Word

/-! # The actual selected source word and its placed wire map -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData

open Execution
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

/-- The enable layout selects the original complete source digit, including its high bit. -/
def selectedSourceWord : EncodedBit.Word (encoding capacity) (highRemaining + lowWidth + 1) :=
  (Enable.layout capacity data.source.stream (highRemaining + lowWidth) bounded).source

/-- Every selected bit is an actual distinct position in the original encoded bank. -/
lemma selectedSourceWord_injective :
    Function.Injective fun index => (data.selectedSourceWord.bit index).wire :=
  (Enable.layout capacity data.source.stream (highRemaining + lowWidth) bounded).source_injective

/-- Transport that actual word by the same full ordered physical-wire equality. -/
def selectedSourceWires : Fin (highRemaining + lowWidth + 1) ↪ Fin ctx.systemCount :=
  placedWordWires (QubitLayout.canonical (encoding capacity).width) data.source.sameWires
    data.selectedSourceWord data.selectedSourceWord_injective

/-- The typed map is exactly the original placed source selector. -/
lemma selectedSourceWires_original :
    data.selectedSourceWires = placedWordWires
      (QubitLayout.canonical (encoding capacity).width) data.source.sameWires
      (Enable.layout capacity data.source.stream (highRemaining + lowWidth) bounded).source
      (Enable.layout capacity data.source.stream (highRemaining + lowWidth)
        bounded).source_injective := rfl

end

end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
