/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.PMF.Uniform
import all QuantumAlg.Core.Execution.Reference.Probability
import all QuantumAlg.Util.PMF.FiniteWeights
import all QuantumAlg.Util.PMF.VectorMass
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Probability.Distributions.Uniform
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Moments

/-! # Joint source distribution and its pure reference moments -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

attribute [local irreducible] context

/-- The source, complete parameter and sixteen chronological sample values. -/
def resultShape (N : Nat) : CShape :=
  .product (.bits (residueSamplingBits N))
    (.product (ParameterShape N) (.fixedVector 16 (.bits (measurementBits N))))

/-- One exact source value and its conditional sample vector. -/
def sourceValue {N : Nat} (input : Input N)
    (source : Fin (2 ^ residueSamplingBits N))
    (samples : List.Vector (Fin (measurementBits N) → Bool) 16) :
    (resultShape N).Value :=
  .product (.bits (ShorStyle.Canonical.Sampler.PackedSample.storedBits source))
    (.product (parameterValue input source)
      (.fixedVector (fun index => .bits (samples.get index))))

/-- Pure same-source distribution, independent of the physical batch module. -/
def sourceDistribution {N : Nat} (input : Input N) : PMF (resultShape N).Value :=
  (finiteUniformPMF (Fin (2 ^ residueSamplingBits N))).bind fun source =>
    (PMF.independentReplicateVector (selectedOutcomePMF (parameterValue input source)) 16).map
      (sourceValue input source)

private lemma reference_sum {C Index : Type} [Fintype C] [Fintype Index]
    {R Reference : Register} (state : ExecutionState C (Register.prod R Reference))
    (weight : Index → C → R.Index → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum state (fun value basis => ∑ index, weight index value basis)
        left right =
      ∑ index, ExecutionState.referenceFiberSum state (weight index) left right := by
  simp only [ExecutionState.referenceFiberSum, Finset.sum_mul]
  calc
    _ = ∑ basis : R.Index, ∑ index : Index, ∑ value : C,
        weight index value basis * (state.block value).matrix (basis, left) (basis, right) := by
      apply Finset.sum_congr rfl
      intro basis _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma vector_weight (count width : Nat)
    (values : Fin count → (CShape.bits width).Value)
    (weight : (CShape.fixedVector count (.bits width)).Value → ℂ) :
    weight (.fixedVector values) =
      ∑ samples : List.Vector (Fin width → Bool) count,
        weight (.fixedVector fun index => .bits (samples.get index)) *
          ∏ index, if values index = .bits (samples.get index) then (1 : ℂ) else 0 := by
  let actual : List.Vector (Fin width → Bool) count :=
    List.Vector.ofFn fun index bit => ((values index).bitGet bit).toBool
  have represented : ∀ index, values index = .bits (actual.get index) := by
    intro index
    simp only [actual, List.Vector.get_ofFn]
    cases values index
    rfl
  have indicator (samples : List.Vector (Fin width → Bool) count) :
      (∏ index, if values index = .bits (samples.get index) then (1 : ℂ) else 0) =
        if samples = actual then 1 else 0 := by
    by_cases same : samples = actual
    · subst samples
      simp only [represented, ite_true, Finset.prod_const_one]
    · rw [ite_eq_right same]
      have different : ∃ index, values index ≠ .bits (samples.get index) := by
        by_contra none
        push Not at none
        apply same
        apply List.Vector.ext
        intro index
        exact CShape.Value.bits.inj ((none index).symm.trans (represented index))
      obtain ⟨index, different⟩ := different
      exact Finset.prod_eq_zero (Finset.mem_univ index) (ite_eq_right different)
  simp_rw [indicator]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg weight (congrArg CShape.Value.fixedVector (funext represented))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (input : Input N)

/-- Joint structural read of the actual source, parameter and sixteen slots. -/
def sourceRead : CInputRef (context base noQuantum N) (resultShape N) :=
  .product (.storage (sourceRef base noQuantum N).toCStorageRef)
    (.product (.storage (parameterRef base noQuantum N).toCStorageRef)
      (.fixedVector fun index => .storage (terminalRef base noQuantum N index).toCStorageRef))

private lemma source_read_weight (store : Store (context base noQuantum N))
    (weight : (resultShape N).Value → ℂ) :
    weight (store.read (sourceRead base noQuantum N)) =
      ∑ samples : List.Vector (Fin (measurementBits N) → Bool) 16,
        weight (.product (store.read (.storage (sourceRef base noQuantum N).toCStorageRef))
          (.product (store.read (.storage (parameterRef base noQuantum N).toCStorageRef))
            (.fixedVector fun index => .bits (samples.get index)))) *
          terminalIndicator base noQuantum N 16 id samples.get store :=
  vector_weight 16 (measurementBits N)
    (fun index => store.read (.storage (terminalRef base noQuantum N index).toCStorageRef))
    (fun outcomes => weight
      (.product (store.read (.storage (sourceRef base noQuantum N).toCStorageRef))
        (.product (store.read (.storage (parameterRef base noQuantum N).toCStorageRef)) outcomes)))

private lemma sourceDistribution_weighted (input : Input N)
    (weight : (resultShape N).Value → ℂ) :
    (∑ output : (resultShape N).Value,
      ((sourceDistribution input output).toReal : ℂ) * weight output) =
      ∑ source : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          ∑ samples : List.Vector (Fin (measurementBits N) → Bool) 16,
            ((PMF.independentReplicateVector
              (selectedOutcomePMF (parameterValue input source)) 16 samples).toReal : ℂ) *
              weight (sourceValue input source samples) := by
  unfold sourceDistribution
  rw [PMF.sum_bind_toReal_mul]
  apply Finset.sum_congr rfl
  intro source _
  rw [PMF.sum_map_toReal_mul, finiteUniformPMF_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv]

private lemma source_moment (input : Input N)
    (weight : (resultShape N).Value → ℂ) :
    (∑ samples : List.Vector (Fin (measurementBits N) → Bool) 16,
      ∑ source : Fin (2 ^ residueSamplingBits N),
        (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) *
          (weight (sourceValue input source samples) *
            ∏ index : Fin 16,
              ((selectedOutcomePMF (parameterValue input source)
                (samples.get index)).toReal : ℂ))) =
      ∑ output : (resultShape N).Value,
        ((sourceDistribution input output).toReal : ℂ) * weight output := by
  rw [Finset.sum_comm, sourceDistribution_weighted N input weight]
  apply Finset.sum_congr rfl
  intro source _
  rw [← Finset.mul_sum]
  apply congrArg (fun value : ℂ => (((2 ^ residueSamplingBits N : Nat) : ℝ)⁻¹ : ℂ) * value)
  apply Finset.sum_congr rfl
  intro samples _
  rw [PMF.independentReplicateVector_toReal_prod, Complex.ofReal_prod]
  exact mul_comm _ _

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
