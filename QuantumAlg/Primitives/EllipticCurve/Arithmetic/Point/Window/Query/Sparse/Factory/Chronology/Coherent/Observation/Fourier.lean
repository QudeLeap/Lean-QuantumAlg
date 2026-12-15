/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.FullRange.Effects
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Readout
import all QuantumAlg.Util.Logic.Ite

/-! # The original Fourier event observable as a sum over complete measurement masks -/

namespace QuantumAlg.EllipticCurve.FullRange.FreeWidth

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

variable (width : Nat) (Output : Register) (evaluate : Branch width → Output.Index)
  (event : Branch width → Bool) (Reference : Register)

private abbrev BranchIndex := ((Geometry.branchRegister width).prod Reference).Index

private def idealFrequencyCross (frequency : Branch width)
    (left right : BranchIndex width Reference) : ℂ :=
  star (readoutCoefficient width frequency left.1) *
    readoutCoefficient width frequency right.1

private lemma readout_operator_branch_entry
    (frequency : Branch width) (output : Output.Index) (reference : Reference.Index)
    (branch : BranchIndex width Reference) :
    readoutOperator width Output Reference
        ((prodEquiv frequency, output), reference)
        (oracleEmbedding width Output evaluate Reference branch) =
      if output = evaluate branch.1 ∧ reference = branch.2 then
        readoutCoefficient width frequency branch.1 else 0 := by
  unfold readoutOperator
  rw [UnitaryOperator.prodTensor_apply, UnitaryOperator.prodTensor_apply]
  change (readoutCoefficient width frequency branch.1 *
    (1 : HilbertOperator Output) output (evaluate branch.1)) *
    (1 : HilbertOperator Reference) reference branch.2 = _
  simp only [Matrix.one_apply]
  by_cases sameOutput : output = evaluate branch.1 <;>
    by_cases sameReference : reference = branch.2 <;> simp [sameOutput, sameReference]

private lemma readout_effect_diagonal :
    (readoutEffect width Output event Reference).matrix =
      Matrix.diagonal (fun output =>
        if readoutEvent width Output event Reference output = true then (1 : ℂ) else 0) := by
  change Matrix.diagonal _ = _
  apply congrArg Matrix.diagonal
  funext output
  exact ite_decisions_irrel _ _ _ _

private lemma diagonal_pullback_entry {Index : Type} [Fintype Index] [DecidableEq Index]
    (operator : Matrix Index Index ℂ) (diagonal : Index → ℂ) (left right : Index) :
    (operator.conjTranspose * Matrix.diagonal diagonal * operator) left right =
      ∑ output : Index, star (operator output left) * diagonal output * operator output right := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

private def frequencyOutputEquiv :
    (Branch width × (Output.Index × Reference.Index)) ≃
      (outputRegister width Output Reference).Index :=
  (Equiv.prodCongr prodEquiv (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm

private lemma frequency_output_equiv_apply (frequency : Branch width) (output : Output.Index)
    (reference : Reference.Index) :
    frequencyOutputEquiv width Output Reference (frequency, (output, reference)) =
      ((prodEquiv frequency, output), reference) := rfl

private lemma branch_effect_frequency_cross (left right : BranchIndex width Reference) :
    (branchEffect width Output evaluate event Reference).matrix left right =
      ∑ frequency : Branch width,
        if event frequency = true ∧ evaluate left.1 = evaluate right.1 ∧ left.2 = right.2 then
          idealFrequencyCross width Reference frequency left right else 0 := by
  let unitary : HilbertOperator (outputRegister width Output Reference) :=
    readoutOperator width Output Reference
  let embed := oracleEmbedding width Output evaluate Reference
  have entry (frequency : Branch width) (output : Output.Index) (reference : Reference.Index)
      (branch : BranchIndex width Reference) :
      unitary ((prodEquiv frequency, output), reference) (embed branch) =
        if output = evaluate branch.1 ∧ reference = branch.2 then
          readoutCoefficient width frequency branch.1 else 0 :=
    readout_operator_branch_entry width Output evaluate Reference frequency output reference
      branch
  change (unitary.conjTranspose * (readoutEffect width Output event Reference).matrix * unitary)
    (embed left) (embed right) = _
  rw [readout_effect_diagonal, diagonal_pullback_entry]
  rw [← (frequencyOutputEquiv width Output Reference).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro frequency _
  rw [Fintype.sum_prod_type]
  simp only [frequency_output_equiv_apply, entry,
    readoutEvent, Equiv.symm_apply_apply, idealFrequencyCross]
  by_cases chosen : event frequency = true
  · simp only [chosen, ite_true, mul_one, true_and]
    rw [Finset.sum_eq_single (evaluate left.1)]
    · rw [Finset.sum_eq_single left.2]
      · by_cases sameOut : evaluate left.1 = evaluate right.1 <;>
          by_cases sameRef : left.2 = right.2 <;> simp [sameOut, sameRef]
      · intro other _ different
        simp [different]
      · simp
    · intro other _ different
      apply Finset.sum_eq_zero
      intro ref _
      simp [different]
    · simp
  · simp [chosen]

end

end QuantumAlg.EllipticCurve.FullRange.FreeWidth
