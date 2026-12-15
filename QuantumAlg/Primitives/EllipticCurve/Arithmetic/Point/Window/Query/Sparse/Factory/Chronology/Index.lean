/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index

/-! # Recover the chronological position of each actual two-stream row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

private def positionForWindowIndex {totalBits : Nat} (index : Sampling.WindowIndex totalBits) :
    Fin (Sampling.windowCount totalBits + Sampling.windowCount totalBits) :=
  if index.stream.val = 0 then index.logical.rev.castAdd (Sampling.windowCount totalBits)
  else index.logical.rev.natAdd (Sampling.windowCount totalBits)

private lemma chronologicalIndex_positionForWindowIndex {totalBits : Nat}
    (index : Sampling.WindowIndex totalBits) :
    Sampling.chronologicalIndex totalBits (positionForWindowIndex index) = index := by
  obtain ⟨stream, logical⟩ := index
  by_cases first : stream.val = 0
  · have zero : stream = 0 := Fin.ext first
    subst stream
    simp only [positionForWindowIndex, Fin.val_zero, ite_true,
      Sampling.chronologicalIndex_first, Fin.rev_rev]
  · have second : stream = 1 := Fin.ext (by have bound := stream.isLt; omega)
    subst stream
    simp only [positionForWindowIndex, Fin.val_one, Nat.one_ne_zero, ite_false,
      Sampling.chronologicalIndex_second, Fin.rev_rev]

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
