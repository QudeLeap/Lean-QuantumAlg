/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Clean
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Accumulate.Inactive

/-!
# Original-bank negative square with complete clean-word restoration

The copied third word is an existing zero word on the actual point bank.
The real inverse MAC subtracts the source square from an arbitrary original
canonical accumulator. Copy and uncopy restore that same third word.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseAccumulate.Square

noncomputable section

open QuantumAlg.EncodedBit

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)
  (odd : Sparse.modulus params % 2 = 1)
  (outer : EncodedBit (Placement.restEncoding within ports))

/-- The same original source, accumulator and clean third word form the entire native program. -/
def program : SparseClean.Circuit capacity :=
  (Placement.layout within ports).place
    (Sparse.Accumulate.Square.program params odd (Placement.restEncoding within ports) outer)

/-- All original paid copies and inverse-MAC events remain in their actual chronological order. -/
lemma point_sparse_square_event_trace : (program params within ports odd outer).eventTrace =
    (Sparse.Accumulate.Square.program params odd
      (Placement.restEncoding within ports) outer).eventTrace :=
  (Placement.layout within ports).place_eventTrace _

/-- The same physical position map transports every native ordered argument. -/
lemma point_sparse_square_native_word : (program params within ports odd outer).nativeWord =
    (Sparse.Accumulate.Square.program params odd
      (Placement.restEncoding within ports) outer).nativeWord.map
        (NativeInstruction.relabel (Placement.layout within ports).nativeAddressMap) :=
  (Placement.layout within ports).place_nativeWord _

/-- Canonical source and arbitrary canonical accumulator execute with exact full-frame phase. -/
lemma point_sparse_square_grouped_ket (environment : OracleModel.empty.Interpretation)
    (source target : Sparse.Word params) (sourceCanonical : Sparse.Canonical params source)
    (targetCanonical : Sparse.Canonical params target) (retained : Placement.Rest within ports) :
    (program params within ports odd outer).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode
          ((Placement.layout within ports).grouping.symm
            (((((source, target), false), (false, false)),
              (Sparse.Horner.zeroWord params, retained))))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode
          ((Placement.layout within ports).grouping.symm
            (((((source, Sparse.Accumulate.Inverse.differenceWord params source source target
                (outer.get retained)), false), (false, false)),
              (Sparse.Horner.zeroWord params, retained)))))) := by
  exact (Placement.layout within ports).place_ket_of_eq
    (Sparse.Accumulate.Square.program params odd (Placement.restEncoding within ports) outer)
    _ _ (Sparse.Accumulate.Square.program_canonical params odd
      (Placement.restEncoding within ports) outer environment source target
      sourceCanonical targetCanonical retained)

/-- An inactive selector retains arbitrary binary source and accumulator words on the whole bank. -/
lemma point_sparse_square_inactive_ket (environment : OracleModel.empty.Interpretation)
    (source target : Sparse.Word params) (retained : Placement.Rest within ports)
    (inactive : outer.get retained = false) :
    (program params within ports odd outer).applyNormalized environment
      (NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode
          ((Placement.layout within ports).grouping.symm
            (((((source, target), false), (false, false)),
              (Sparse.Horner.zeroWord params, retained))))))) =
      NormalizedVector.ket ((QubitLayout.canonical _).basisEquiv.symm
        ((Frame.encoding capacity).encode
          ((Placement.layout within ports).grouping.symm
            (((((source, target), false), (false, false)),
              (Sparse.Horner.zeroWord params, retained)))))) := by
  exact (Placement.layout within ports).place_ket_of_eq
    (Sparse.Accumulate.Square.program params odd (Placement.restEncoding within ports) outer)
    _ _ (Sparse.Accumulate.Square.program_inactive params odd
      (Placement.restEncoding within ports) outer environment source target retained inactive)

end
end SparseAccumulate.Square
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
