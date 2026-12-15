/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Distribution
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Moments.Sampled
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Circuit
import all QuantumAlg.Util.PMF.FiniteWeights
import Mathlib.Basic.ENNReal.Inv

/-!
# Exact finite weights of the original complete batch PMF

The original uniform-source and conditional-vector distribution has precisely
the nested finite sum appearing in the actual execution's full-reference
identity. Characteristic weights therefore yield its exact point probabilities.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatch

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The independent complete source PMF has the exact nested weight derived by the native batch. -/
lemma nativeBatch_sourceDistribution_weighted {N : Nat} (input : Input N)
    (weight : (resultShape N).Value → ℂ) :
    (∑ output : (resultShape N).Value,
      ((sourceDistribution input output).toReal : ℂ) * weight output) =
      ∑ source : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          conditionalMoment
            (fun parameter sample outcomes => weight
              (.product sample (.product parameter (.fixedVector outcomes))))
            (parameterValue input source)
            (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits source)) := by
  unfold sourceDistribution
  rw [PMF.sum_bind_toReal_mul]
  apply Finset.sum_congr rfl
  intro source _
  rw [PMF.sum_map_toReal_mul, finiteUniformPMF_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv]
  have sourceLaw : selectedOutcomePMF (parameterValue input source) =
      (ShortDLP.measurement (ShortDLP.CompiledMAU.registerParameters
        (shortLogBits N) (tradeoffBits N) (arithmeticBits N))).outcomePMF
        (ShortDLP.CompiledMAU.evolvedState (shortLogBits N) (tradeoffBits N)
          (arithmeticBits N) N (parameterUnit (parameterValue input source))
          (parameterTarget (parameterValue input source))) := by
    unfold selectedOutcomePMF
    rw [dite_eq_left (show 1 < N ∧ N < 2 ^ arithmeticBits N from
      ⟨input.modulus_gt_one, modulus_lt_arithmeticCapacity N⟩)]
    exact (ShortDLP.CompiledMAU.outcomePMF_eq_ideal
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
      (parameterUnit (parameterValue input source))
      (parameterTarget (parameterValue input source))
      input.modulus_gt_one (modulus_lt_arithmeticCapacity N)).symm
  simp only [sourceLaw, conditionalMoment, sourceValue]

/-- A characteristic weight extracts the same source PMF's exact probability of one output. -/
lemma nativeBatch_sourceDistribution_indicator {N : Nat} (input : Input N)
    (selected : (resultShape N).Value) :
    (∑ source : Fin (2 ^ residueSamplingBits N),
      (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
        conditionalMoment
          (fun parameter sample outcomes =>
            (fun output : (resultShape N).Value => if output = selected then 1 else 0)
              (.product sample (.product parameter (.fixedVector outcomes))))
          (parameterValue input source)
          (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits source))) =
      ((sourceDistribution input selected).toReal : ℂ) :=
  (nativeBatch_sourceDistribution_weighted input
    (fun output => if output = selected then 1 else 0)).symm.trans
    (PMF.sum_toReal_indicator (sourceDistribution input) selected)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatch
