/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.FreeWidth.Effects
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Recovery.FullRange.Kernel
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Readout

/-!
# Complete ideal Fourier amplitudes at an independent physical width

An exact evaluation-fiber law connects a finite output basis to the existing
cyclic kernel. The physical width is free, and no source-range cutoff or
equality with a canonical order width occurs.
-/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

/-- The old analytic kernel uses precisely this full-source Fourier coefficient. -/
lemma readoutCoefficient_mul_amplitude (width : Nat) (raw source : Branch width) :
    readoutCoefficient width raw source * branchAmplitude width source =
      rawFourierCoefficient width raw.1 source.1 *
        rawFourierCoefficient width raw.2 source.2 := by
  unfold readoutCoefficient
  rw [UnitaryOperator.tensor_apply]
  simp only [Equiv.symm_apply_apply, rawFourierCoefficient, qpeReadout_binary_matrix,
    branchAmplitude]
  ring

/-- Every full-source amplitude is extended injectively and then Fourier transformed. -/
def fourierState (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index)
    {Reference : Register} (reference : NormalizedVector Reference) :
    NormalizedVector (outputRegister width Output Reference) :=
  let prepared := Geometry.sourceState width reference
  (readoutOperator width Output Reference).apply
    (NormalizedVector.ofVector
      (Effect.extensionVector (oracleEmbedding width Output evaluate Reference) prepared.vec)
      (by rw [Effect.norm_extensionVector _
            (oracleEmbedding_injective width Output evaluate Reference), prepared.norm_eq_one]))

/-- The ideal source observable equals the event weight after the same complete readout. -/
lemma branchEffect_fullSource_weight (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (event : Branch width → Bool)
    {Reference : Register} (reference : NormalizedVector Reference) :
    (branchEffect width Output evaluate event Reference).weight
        (DensityOperator.ofPure (Geometry.sourceState width reference)) =
      (readoutEffect width Output event Reference).weight
        (DensityOperator.ofPure (fourierState width Output evaluate reference)) := by
  let prepared := Geometry.sourceState width reference
  let extended : NormalizedVector (outputRegister width Output Reference) :=
    NormalizedVector.ofVector
      (Effect.extensionVector (oracleEmbedding width Output evaluate Reference) prepared.vec)
      (by rw [Effect.norm_extensionVector _
            (oracleEmbedding_injective width Output evaluate Reference), prepared.norm_eq_one])
  have preparedBound : ‖prepared.vec‖ ≤ 1 := by rw [prepared.norm_eq_one]
  have extendedBound : ‖extended.vec‖ ≤ 1 := by rw [extended.norm_eq_one]
  have bridge := branchEffect_weight width Output evaluate event Reference
    prepared.vec preparedBound
  change (branchEffect width Output evaluate event Reference).weight
      (DensityOperator.ofSubnormalizedVector prepared.vec preparedBound) =
    (readoutEffect width Output event Reference).weight
      (DensityOperator.applyUnitary (readoutOperator width Output Reference)
        (DensityOperator.ofSubnormalizedVector extended.vec extendedBound)) at bridge
  simp only [DensityOperator.ofSubnormalizedVector_of_normalized] at bridge
  rw [← DensityOperator.ofPure_apply] at bridge
  exact bridge

/-- The same complete coherent extension is a finite Fourier fiber sum. -/
lemma readout_extension_entry (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) (Reference : Register)
    (vector : HilbertVector ((Geometry.branchRegister width).prod Reference))
    (frequency : Branch width) (output : Output.Index) (reference : Reference.Index) :
    (readoutOperator width Output Reference).applyVec
        (Effect.extensionVector (oracleEmbedding width Output evaluate Reference) vector)
          ((prodEquiv frequency, output), reference) =
      ∑ right : Fin (2 ^ width), ∑ left : Fin (2 ^ width),
        readoutCoefficient width frequency (left, right) *
          (if evaluate (left, right) = output then vector ((left, right), reference) else 0) := by
  change HilbertOperator.applyVec _ (Effect.extensionVector _ vector) _ = _
  rw [Effect.extensionVector, HilbertOperator.applyVec_sum]
  simp only [HilbertOperator.applyVec_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, HilbertOperator.applyVec_ket, readoutOperator,
    UnitaryOperator.prodTensor_apply, oracleEmbedding]
  change (∑ branch : (Branch width × Reference.Index), vector branch *
      (readoutCoefficient width frequency branch.1 *
        (if output = evaluate branch.1 then 1 else 0) *
        (if reference = branch.2 then 1 else 0))) = _
  simp only [Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro right _
  apply Finset.sum_congr rfl
  intro left _
  by_cases same : evaluate (left, right) = output
  · simp only [same, ite_true]
    exact mul_comm _ _
  · simp [same, Ne.symm same]

/-- An exact cyclic fiber description gives every selected amplitude, including Reference. -/
lemma fourierState_selected_entry (width : Nat) (Output : Register)
    (evaluate : Branch width → Output.Index) {order : Nat}
    (secret : ZMod order) (cyclicLabel : ZMod order → Output.Index)
    (fiber : ∀ (branch : Branch width) (residue : ZMod order),
      evaluate branch = cyclicLabel residue ↔
        (branch.1.val : ZMod order) - secret * (branch.2.val : ZMod order) = residue)
    {Reference : Register} (reference : NormalizedVector Reference)
    (raw : Branch width) (residue : ZMod order) (label : Reference.Index) :
    fourierState width Output evaluate reference
        ((prodEquiv raw, cyclicLabel residue), label) =
      idealKernel width 0 secret raw.1 raw.2 residue * reference label := by
  let prepared := Geometry.sourceState width reference
  change (readoutOperator width Output Reference).applyVec
    (Effect.extensionVector (oracleEmbedding width Output evaluate Reference) prepared.vec) _ = _
  rw [readout_extension_entry width Output evaluate Reference prepared.vec raw
    (cyclicLabel residue) label]
  unfold idealKernel CyclicFourier.fiberAmplitude
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro left _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro right _
  have fiberAt := fiber (left, right) residue
  have sameResidue : (left.val : ZMod order) - secret * right.val = residue ↔
      (0 : ZMod order) + left.val + (-secret * right.val) = residue := by
    rw [zero_add, sub_eq_add_neg, neg_mul]
  rw [sameResidue] at fiberAt
  change _ * (if evaluate (left, right) = cyclicLabel residue then
    branchAmplitude width (left, right) * reference label else 0) = _
  by_cases same : evaluate (left, right) = cyclicLabel residue
  · rw [ite_eq_left same, ite_eq_left (fiberAt.mp same)]
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun value : ℂ => value * reference label)
        (readoutCoefficient_mul_amplitude width raw (left, right)))
  · rw [ite_eq_right same, ite_eq_right (fun accepted => same (fiberAt.mpr accepted))]
    simp only [mul_zero, zero_mul]

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
