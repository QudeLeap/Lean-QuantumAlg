/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Util.Matrix.Fibers

/-!
# Three chronological stages over complete finite records

A deterministic prefix, an outcome-dependent middle record and a deterministic
tail compose over their original matrix blocks. Every outcome and every source
in a classical fiber is retained. No injectivity, normalization or positivity
condition is needed for this matrix identity.
-/

@[expose] public section

namespace QuantumAlg.MatrixFibers

noncomputable section

open scoped BigOperators

/-- Compose the three actual record maps without identifying distinct original fibers. -/
lemma recorded_stages {Original Prefix Returned Path Final ι : Type*}
    [Fintype Original] [Fintype Prefix] [Fintype Returned] [Fintype Path] [Fintype ι]
    [DecidableEq Prefix] [DecidableEq Returned] [DecidableEq Final]
    (prefixMap : Original → Prefix) (resetMap : Prefix → Path → Returned)
    (finishMap : Returned → Final)
    (before : Original → Matrix ι ι ℂ) (reset : Prefix → Path → Matrix ι ι ℂ)
    (after : Returned → Matrix ι ι ℂ)
    (initial : Original → Matrix ι ι ℂ) (prefixBlocks : Prefix → Matrix ι ι ℂ)
    (actual : Matrix ι ι ℂ) (final : Final)
    (prefixEquation : ∀ previous, prefixBlocks previous =
      ∑ original, if prefixMap original = previous then
        before original * initial original * (before original).conjTranspose else 0)
    (execution : actual =
      ∑ returned, if finishMap returned = final then
        ∑ previous, ∑ path, if resetMap previous path = returned then
          after returned * reset previous path * prefixBlocks previous *
            (reset previous path).conjTranspose * (after returned).conjTranspose else 0
      else 0) :
    actual = ∑ original, ∑ path, if finishMap (resetMap (prefixMap original) path) = final then
      (after (resetMap (prefixMap original) path) *
        (reset (prefixMap original) path * before original)) * initial original *
      (after (resetMap (prefixMap original) path) *
        (reset (prefixMap original) path * before original)).conjTranspose
      else 0 := by
  classical
  let kernel := fun previous path => after (resetMap previous path) * reset previous path
  let blocks := fun original =>
    before original * initial original * (before original).conjTranspose
  let selected := fun previous path => finishMap (resetMap previous path) = final
  calc
    actual = ∑ previous, ∑ path, if selected previous path then
        kernel previous path * prefixBlocks previous * (kernel previous path).conjTranspose
        else 0 := by
      rw [execution, collapse_record_sum]
      simp only [selected, kernel, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ∑ previous, ∑ path, if selected previous path then
        kernel previous path *
          (∑ original, if prefixMap original = previous then blocks original else 0) *
          (kernel previous path).conjTranspose else 0 := by
      simp only [prefixEquation, blocks]
    _ = ∑ original, ∑ path, if selected (prefixMap original) path then
        kernel (prefixMap original) path * blocks original *
          (kernel (prefixMap original) path).conjTranspose else 0 :=
      pushforward_kernel prefixMap kernel blocks selected
    _ = _ := by
      simp only [selected, kernel, blocks, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end

end QuantumAlg.MatrixFibers
