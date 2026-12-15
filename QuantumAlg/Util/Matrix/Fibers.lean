/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite sums over deterministic fibers

These identities retain every source of a many-to-one record map. Matrix
kernels may depend on both the intermediate record and the finite outcome.
-/

@[expose] public section

namespace QuantumAlg.MatrixFibers

noncomputable section

open scoped BigOperators

/-- Eliminate an intermediate record while retaining its final-record filter. -/
lemma collapse_record_sum {C P R F α : Type*}
    [Fintype C] [Fintype P] [Fintype R] [DecidableEq R] [DecidableEq F]
    [AddCommMonoid α] (g : C → P → R) (h : R → F) (term : C → P → R → α)
    (final : F) :
    (∑ record : R, if h record = final then
      (∑ source : C, ∑ outcome : P,
        if g source outcome = record then term source outcome record else 0) else 0) =
      ∑ source : C, ∑ outcome : P,
        if h (g source outcome) = final then term source outcome (g source outcome) else 0 := by
  have distribute (record : R) :
      (if h record = final then
        (∑ source : C, ∑ outcome : P,
          if g source outcome = record then term source outcome record else 0) else 0) =
        ∑ source : C, ∑ outcome : P, if g source outcome = record then
          (if h record = final then term source outcome record else 0) else 0 := by
    by_cases selected : h record = final
    · simp only [selected, ite_true]
    · simp only [selected, ite_false, ite_self, Finset.sum_const_zero]
  simp_rw [distribute]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro source _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro outcome _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Apply a record-dependent matrix kernel to every source in a pushforward fiber.
No injectivity, positivity, normalization, or unitarity assumption is required. -/
lemma pushforward_kernel {C D P ι : Type*}
    [Fintype C] [Fintype D] [Fintype P] [Fintype ι] [DecidableEq D]
    (f : C → D) (kernel : D → P → Matrix ι ι ℂ) (block : C → Matrix ι ι ℂ)
    (choose : D → P → Prop) [∀ record outcome, Decidable (choose record outcome)] :
    (∑ record : D, ∑ outcome : P, if choose record outcome then
      kernel record outcome *
        (∑ source : C, if f source = record then block source else 0) *
        (kernel record outcome).conjTranspose else 0) =
      ∑ source : C, ∑ outcome : P, if choose (f source) outcome then
        kernel (f source) outcome * block source *
          (kernel (f source) outcome).conjTranspose else 0 := by
  have distribute (record : D) (outcome : P) :
      (if choose record outcome then
        kernel record outcome *
          (∑ source : C, if f source = record then block source else 0) *
          (kernel record outcome).conjTranspose else 0) =
        ∑ source : C, if f source = record then
          (if choose record outcome then kernel record outcome * block source *
            (kernel record outcome).conjTranspose else 0) else 0 := by
    by_cases selected : choose record outcome
    · simp only [selected, ite_true, Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro source _
      by_cases same : f source = record
      · simp only [same, ite_true]
      · simp only [same, ite_false, Matrix.mul_zero, Matrix.zero_mul]
    · simp only [selected, ite_false, ite_self, Finset.sum_const_zero]
  calc
    _ = ∑ record : D, ∑ outcome : P, ∑ source : C, if f source = record then
        (if choose record outcome then kernel record outcome * block source *
          (kernel record outcome).conjTranspose else 0) else 0 := by
      simp_rw [distribute]
    _ = ∑ record : D, ∑ source : C, ∑ outcome : P, if f source = record then
        (if choose record outcome then kernel record outcome * block source *
          (kernel record outcome).conjTranspose else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro record _
      exact Finset.sum_comm
    _ = _ := by
      simpa only [ite_true] using
        (collapse_record_sum (fun source (_ : P) => f source) (fun (_ : D) => ())
          (fun source outcome record => if choose record outcome then
            kernel record outcome * block source *
              (kernel record outcome).conjTranspose else 0) ())

end

end QuantumAlg.MatrixFibers
