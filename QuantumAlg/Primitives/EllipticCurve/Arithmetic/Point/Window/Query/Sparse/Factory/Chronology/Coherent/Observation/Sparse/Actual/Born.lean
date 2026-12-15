/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Born
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Actual.Steps

/-! # The actual paid windows supply both columns in the verified Born comparison -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Window.Source ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source.PreparedReset
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] windowSequenceDomain

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (witness : Input.Witness capacity scalarWidth)

-- Read the original field modulus at the explicitly indexed actual window witness.
private def SparseRoundModulusMatches : Prop :=
  Arithmetic.Sparse.modulus params = witness.curve.field.modulus

variable {History : Type} [historyFinite : Fintype History]
  (original : OriginalPairedRecord base capacity scalarWidth empty services (History := History))

-- The paid step consumes the original large-order and actual offset witnesses.
omit historyFinite in
private lemma sparse_observed_steps_at_actual_offset
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (sameModulus : SparseRoundModulusMatches capacity scalarWidth params witness)
    (large : @FirstWindowLargeOrder capacity scalarWidth witness) :
    SparseObservedColumnSteps base capacity scalarWidth empty params within odd nontrivial
      services environment Reference witness
      (@actualObservationOffset base capacity scalarWidth empty services History original) :=
  let atOffset := @sparse_observed_paid_steps base capacity scalarWidth empty params within odd
    nontrivial services environment Reference witness
  let offset := @actualObservationOffset base capacity scalarWidth empty services History original
  let build := atOffset offset
  build legal sameModulus large

-- The returned actual mask record keeps the same original Store and reference.
private def sparse_paid_same_mask_record (event : Branch (Nat.add scalarWidth 4) → Bool)
    (legal : @SparseObservationOffsetLegal base capacity scalarWidth empty services witness
      History original)
    (sameModulus : SparseRoundModulusMatches capacity scalarWidth params witness)
    (large : @FirstWindowLargeOrder capacity scalarWidth witness)
    (rows : ReservedObservationInitialStore base capacity scalarWidth empty params
      within odd nontrivial witness original.1) :=
  let stepsAtRecord := @sparse_observed_steps_at_actual_offset base capacity scalarWidth empty
    params within odd nontrivial services environment Reference witness History original
  let steps := stepsAtRecord legal sameModulus large
  let observe := @sparse_paid_same_mask_record_of_steps base capacity scalarWidth empty params
    within odd nontrivial services environment Reference witness History historyFinite original
    event
  observe legal steps rows

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
