/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Window.Checked
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.SparseFloor

/-! # The paid first-round measurement closes the sparse retry law -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

attribute [local irreducible] Sampling.windowCount Circuit.execute Circuit.pathFintype

private lemma sparse_scoped_checked : ScopedOutputLaw := by
  unfold ScopedOutputLaw
  intro w s params within odd nontrivial services environment R entry witness valid large modulus
    count threshold bounded lower
  let start := Execution.State.skip entry.state
  let data := SecretInput.ofKnownOrderProblem (ECDLP.Canonical.problem witness.instanceData)
  let born := @sparse_round_born_of_paid_records w s params within odd nontrivial services
    witness data environment R Unit inferInstance start valid large modulus
  exact @sparse_scoped_checked_of_born w s params within odd nontrivial services environment R
    entry witness valid large modulus born count threshold bounded lower

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
