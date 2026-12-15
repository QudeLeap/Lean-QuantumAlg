/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.NormalizedChronologicalColumns
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Mask.Amplitude

/-! # Normalize a chronological column using its measured arithmetic mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumFourierTransform.Semiclassical

noncomputable section

private def ReindexedColumnWeight {Raw : Type} (recorded : Raw → ℂ) : Type :=
  { measured : Raw → ℂ // ∀ raw, recorded raw = measured raw }

private def reindexed_column_weight {Index : Type}
    (mask : Index → Type) (width : Index → Nat) (arithmetic : ∀ index, mask index → ℂ)
    (indices : List Index)
    (selected : ChronologicalMasks (fun index => mask index × Bits (width index))
      indices → ChronologicalMasks mask indices)
    (same : ReindexedMaskTagsAgree mask width indices selected) :
    ReindexedColumnWeight
      (@arithmeticMaskAmplitude Index (fun index => mask index × Bits (width index))
        (fun index pair => arithmetic index pair.1) indices) :=
  let amplitude := arithmeticMaskAmplitude arithmetic indices
  let measured := fun raw => amplitude (selected raw)
  let recorded := @reindexed_arithmetic_mask_amplitude Index mask width arithmetic indices
    selected same
  ⟨measured, recorded⟩

universe u

private def ReindexedColumnWeight.apply {Raw : Type} {recorded : Raw → ℂ}
    (weights : ReindexedColumnWeight recorded) {Result : (Raw → ℂ) → Sort u}
    (consume : (measured : Raw → ℂ) → (∀ raw, recorded raw = measured raw) → Result measured) :
    Result weights.val :=
  consume weights.val weights.property

private def ReindexedColumnSelection {Index : Type}
    (mask : Index → Type) (width : Index → Nat) (indices : List Index) : Type :=
  ChronologicalMasks (fun index => mask index × Bits (width index)) indices →
    ChronologicalMasks mask indices

private def normalized_reindexed_kernel
    {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    {window : WindowIndex totalBits →
      Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment) (Reference : Register)
    (step : WindowStepState window Reference)
    (domain : WindowInputDomain totalBits ctx services Reference)
    (arithmeticMask : WindowIndex totalBits → Type) (readoutWidth : WindowIndex totalBits → Nat)
    (finite : ∀ index, Fintype (arithmeticMask index × Bits (readoutWidth index)))
    (one : ∀ index (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      domain index History state →
      letI := finite index
      AlignedMeasuredColumn (Outcome := arithmeticMask index × Bits (readoutWidth index)) state
        (step index History state))
    (label : List (WindowIndex totalBits) → (ctx.register.prod Reference).Index)
    (phase : List (WindowIndex totalBits) → Store ctx → ℂ)
    (legal : List (WindowIndex totalBits) → Store ctx → Prop)
    (arithmetic : ∀ index, arithmeticMask index → ℂ)
    (advance : OneWindowPhase Reference step domain
      (fun index => arithmeticMask index × Bits (readoutWidth index)) finite one label phase
      legal (fun index mask => arithmetic index mask.1)) :=
  let outcome := fun index => arithmeticMask index × Bits (readoutWidth index)
  normalized_chronological_columns (window := window) environment Reference step domain outcome
    finite one label phase legal (fun index mask => arithmetic index mask.1) advance

private def normalized_chronological_reindexed_columns
    {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel}
    {window : WindowIndex totalBits →
      Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment) (Reference : Register)
    (step : WindowStepState window Reference)
    (domain : WindowInputDomain totalBits ctx services Reference)
    (arithmeticMask : WindowIndex totalBits → Type) (readoutWidth : WindowIndex totalBits → Nat)
    (finite : ∀ index, Fintype (arithmeticMask index × Bits (readoutWidth index)))
    (one : ∀ index (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      domain index History state →
      letI := finite index
      AlignedMeasuredColumn (Outcome := arithmeticMask index × Bits (readoutWidth index)) state
        (step index History state))
    (label : List (WindowIndex totalBits) → (ctx.register.prod Reference).Index)
    (phase : List (WindowIndex totalBits) → Store ctx → ℂ)
    (legal : List (WindowIndex totalBits) → Store ctx → Prop)
    (arithmetic : ∀ index, arithmeticMask index → ℂ)
    (advance : OneWindowPhase Reference step domain
      (fun index => arithmeticMask index × Bits (readoutWidth index)) finite one label phase
      legal (fun index mask => arithmetic index mask.1))
    (indices : List (WindowIndex totalBits))
    {initial terminal : (ctx.register.prod Reference).Index}
    (basis : initial = label indices) (final : label [] = terminal)
    (selected : ReindexedColumnSelection arithmeticMask readoutWidth indices)
    (same : ReindexedMaskTagsAgree arithmeticMask readoutWidth indices selected) :=
  let weights := @reindexed_column_weight _ arithmeticMask readoutWidth arithmetic indices
    selected same
  let consume := @normalized_reindexed_kernel totalBits ctx operations services window
    environment Reference step domain arithmeticMask readoutWidth finite one label phase legal
    arithmetic advance
  let finish := @consume indices initial terminal basis final
  @ReindexedColumnWeight.apply _ _ weights _ (@finish)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
