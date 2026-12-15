/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.P256.Sparse.Parameters
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Parameters
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Validity
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff

/-! # The public P-256 instance fits the same stored-input field and subgroup contracts -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

noncomputable section

open ClassicalRoutines.EllipticCurve PrimeFieldShortWeierstrass

private def p256InputWitness (I : DomainParameters.PublicKeyInstance) : Input.Witness 256 256 where
  curve := actualCurveSpec I
  instanceData := I.toECDLPInstance
  order_le_capacity := by
    change DomainParameters.subgroupOrder ≤ 2 ^ 256
    decide

private lemma p256_input_order (I : DomainParameters.PublicKeyInstance) :
    (p256InputWitness I).instanceData.subgroupOrder = DomainParameters.subgroupOrder := rfl

private lemma p256_input_modulus (I : DomainParameters.PublicKeyInstance) :
    Arithmetic.Sparse.modulus Arithmetic.P256.SparseInstance.parameters =
      (p256InputWitness I).curve.field.modulus :=
  Arithmetic.P256.SparseInstance.modulus_eq.trans (actualCurveSpec_modulus I).symm

private lemma p256_input_large (I : DomainParameters.PublicKeyInstance) :
    ¬ (p256InputWitness I).instanceData.subgroupOrder ≤ SmallOrder.cutoff 256 := by
  rw [p256_input_order]
  decide

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
