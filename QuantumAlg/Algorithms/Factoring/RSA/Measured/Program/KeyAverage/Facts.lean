/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF
import all QuantumAlg.Util.RSA.KeyGeneration
import all QuantumAlg.Util.RSA.GeneratorOrder
import all QuantumAlg.Util.PMF

/-!
# Original ordered-key event and one-time exceptional mass
-/

namespace QuantumAlg.Factoring.RSA.Measured.Program.KeyAverage

noncomputable section

/-- The observed factor belongs to the same ordered key branch that generated its modulus. -/
public def successEvent : Set (Nat × Nat × Option Nat) :=
  {triple | ∃ factor, triple.2.2 = some factor ∧
    (factor = triple.1 ∨ factor = triple.2.1)}

variable (bitWidth : Nat) (nonempty : Nonempty (QuantumAlg.RSA.RSAKeyPairBits bitWidth))

/-- The one-time key exception is the original exact-width common-divisor tail. -/
private def keyFailureBound (width : Nat) : ENNReal :=
  ENNReal.ofReal (QuantumAlg.RSA.GeneratorOrder.keyFailureBound width)

lemma rsaMeasuredKeyAverage_goodKeyMass_ge
    (effective : QuantumAlg.RSA.GeneratorOrder.effectiveCutoffBits ≤ bitWidth) :
    1 - keyFailureBound bitWidth ≤
      (QuantumAlg.RSA.RSAKeyGenBits bitWidth nonempty).toOuterMeasure
        {pair | ¬ 2 ^ QuantumAlg.RSA.GeneratorOrder.gcdLossBits bitWidth ≤
          Nat.gcd (pair.p - 1) (pair.q - 1)} := by
  rw [PMF.eventProbability_eq_one_sub_complement]
  simp only [not_not]
  rw [QuantumAlg.RSA.GeneratorOrder.RSAKeyGenBits_commonDivisorBadMass_eq]
  exact tsub_le_tsub_left (ENNReal.ofReal_le_ofReal
    (QuantumAlg.RSA.GeneratorOrder.keyGenerationBadFraction_le_keyFailureBound effective)) 1

lemma rsaMeasuredKeyAverage_successFloor_of_goodMass_lower (keyLoss retryLoss goodMass
    totalMass : ENNReal)
    (goodLower : (1 : ENNReal) - keyLoss ≤ goodMass)
    (conditionalLower : goodMass * ((1 : ENNReal) - retryLoss) ≤ totalMass) :
    (1 : ENNReal) - (keyLoss + retryLoss) ≤ totalMass := by
  have weighted :
      ((1 : ENNReal) - keyLoss) * ((1 : ENNReal) - retryLoss) ≤
        goodMass * ((1 : ENNReal) - retryLoss) :=
    mul_le_mul_left (α := ENNReal) goodLower ((1 : ENNReal) - retryLoss)
  exact le_trans
    (a := (1 : ENNReal) - (keyLoss + retryLoss))
    (b := ((1 : ENNReal) - keyLoss) * ((1 : ENNReal) - retryLoss))
    (c := totalMass)
    (PMF.one_sub_add_le_mul_one_sub keyLoss retryLoss)
    (le_trans
      (a := ((1 : ENNReal) - keyLoss) * ((1 : ENNReal) - retryLoss))
      (b := goodMass * ((1 : ENNReal) - retryLoss))
      (c := totalMass) weighted conditionalLower)

end

end QuantumAlg.Factoring.RSA.Measured.Program.KeyAverage
