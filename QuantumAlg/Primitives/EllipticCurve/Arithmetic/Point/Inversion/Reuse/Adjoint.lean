/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Reuse.Forward
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Adjoint

/-! # The actual reused forward and fresh backward on identical physical positions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse

noncomputable section

open QuantumAlg.EncodedBit
open MAU.Inversion.SharedEEA.Scanned

/-- Intrinsic adjunction survives the identical real capacity and complementary placement. -/
lemma reused_backward_matrix_adjoint (modulus capacity : Nat) (within : modulus.size ≤ capacity)
    (nontrivial : 1 < modulus) (environment : OracleModel.empty.Interpretation) :
    (backward modulus capacity within nontrivial).matrix environment =
      star ((forward modulus capacity within nontrivial).matrix environment) := by
  unfold backward forward ControlledResidentReuse.WidthPlacement.backward
    ControlledResidentReuse.WidthPlacement.forward ControlledResidentWidthPlacement.place
    WireSubsystem.program FullPlacement.place
  apply UnitaryCircuit.placeAt_matrix_star
  apply UnitaryCircuit.onBinaryPrefix_matrix_star
  rw [ControlledResidentReuse.backward, UnitaryCircuit.dagger_matrix,
    Subsingleton.elim ((AlgorithmGate.oracleFreeAdjoints .empty).interpretation environment)
      environment]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Reuse
