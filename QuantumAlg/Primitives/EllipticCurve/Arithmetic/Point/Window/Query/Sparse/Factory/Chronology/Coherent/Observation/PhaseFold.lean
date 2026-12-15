/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Weight
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Recorded.Column

/-! # Each complete same-record column carries the original measured phase through the fold -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

private def ColumnPhaseLaw {R : Register} (operator : HilbertOperator R)
    (ahead after : R.Index) (arithmetic previous returned : ℂ) : Prop :=
  ∃ scalar : ℂ, PointColumnAction operator ahead after scalar ∧
    previous * scalar = arithmetic * returned

private lemma column_phase_identity {R : Register} (label : R.Index) (phase : ℂ) :
    ColumnPhaseLaw 1 label label 1 phase phase := by
  refine ⟨1, ?_, by rw [mul_one, one_mul]⟩
  unfold PointColumnAction
  rw [HilbertOperator.one_applyVec, one_smul]

private lemma column_phase_of_measured_readout {R : Register} (operator : HilbertOperator R)
    (origin terminal : R.Index) (arithmetic measured before after : ℂ)
    (column : PointColumnAction operator origin terminal (arithmetic * measured))
    (advance : before * measured = after) :
    ColumnPhaseLaw operator origin terminal arithmetic before after := by
  refine ⟨arithmetic * measured, column, ?_⟩
  rw [mul_left_comm before arithmetic measured, advance]

private lemma column_phase_product {R : Register}
    (head tail actual : HilbertOperator R)
    (start middle finish : R.Index)
    (firstArithmetic lastArithmetic before between last emitted : ℂ)
    (headPhase : ColumnPhaseLaw head start middle firstArithmetic before between)
    (tailPhase : ColumnPhaseLaw tail middle finish lastArithmetic between last)
    (operator : actual = tail * head) (record : emitted = last) :
    ColumnPhaseLaw actual start finish (firstArithmetic * lastArithmetic) before emitted := by
  rcases headPhase with ⟨firstWeight, first, starts⟩
  rcases tailPhase with ⟨lastWeight, lastColumn, ends⟩
  subst actual
  subst emitted
  refine ⟨firstWeight * lastWeight, ?_, ?_⟩
  · exact point_column_compose head tail start middle finish firstWeight lastWeight first lastColumn
  · exact chronological_column_phase_product firstWeight lastWeight firstArithmetic lastArithmetic
      before between last starts ends

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex totalBits →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true}
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment) (Reference : Register)
  (step : WindowStepState window Reference)
  (domain : WindowInputDomain totalBits ctx services Reference)
  (outcome : WindowIndex totalBits → Type) (finite : ∀ index, Fintype (outcome index))
  (one : ∀ index (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    domain index History state →
    letI := finite index
    AlignedMeasuredColumn (Outcome := outcome index) state (step index History state))
  (label : List (WindowIndex totalBits) → (ctx.register.prod Reference).Index)
  (phase : List (WindowIndex totalBits) → Store ctx → ℂ)
  (legal : List (WindowIndex totalBits) → Store ctx → Prop)
  (arithmetic : ∀ index, outcome index → ℂ)

private def OneWindowPhase : Prop :=
  ∀ index rest (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : domain index History state)
    (entry : Store ctx × (services.HiddenState × History)) (mask : outcome index),
    legal (index :: rest) entry.1 →
    letI := finite index
    let first := one index History state ready
    let returned := (first.kernel.record entry mask).1
    legal rest returned ∧
      ColumnPhaseLaw (first.kernel.operator entry mask) (label (index :: rest)) (label rest)
        (arithmetic index mask) (phase (index :: rest) entry.1) (phase rest returned)

private def SuffixColumnPhase (indices : List (WindowIndex totalBits)) : Prop :=
  ∀ (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (ready : windowSequenceDomain window Reference step domain indices History state)
    (entry : Store ctx × (services.HiddenState × History))
    (mask : ChronologicalMasks outcome indices),
    legal indices entry.1 →
    letI := chronologicalMaskFintype finite indices
    let whole := certified_fed_outcome_product (window := window) environment Reference step
      domain outcome finite one indices History state ready
    ColumnPhaseLaw (whole.kernel.operator entry mask) (label indices) (label [])
      (arithmeticMaskAmplitude arithmetic indices mask)
      (phase indices entry.1) (phase [] (whole.kernel.record entry mask).1)

private lemma identity_suffix_phase :
    SuffixColumnPhase environment Reference step domain outcome finite one label phase legal
      arithmetic [] := by
  intro History _ state ready entry mask _
  exact column_phase_identity (label []) (phase [] entry.1)

private lemma advance_suffix_phase
    (localColumn : OneWindowPhase Reference step domain outcome finite one label phase legal
      arithmetic)
    (index : WindowIndex totalBits) (rest : List (WindowIndex totalBits))
    (suffix : SuffixColumnPhase environment Reference step domain outcome finite one label
      phase legal arithmetic rest) :
    SuffixColumnPhase environment Reference step domain outcome finite one label phase legal
      arithmetic (index :: rest) := by
  intro History _ state ready entry mask allowed
  let first := one index History state ready.1
  let callback := localColumn index rest History state ready.1 entry mask.1 allowed
  let next := first.kernel.record entry mask.1
  let remainder := step index History state
  let second := suffix _ remainder ready.2 next mask.2 callback.1
  let traces := actual_fed_cons_store_law (window := window) environment Reference step
    domain outcome finite one (Value := ℂ) (phase []) index rest History state ready entry mask
  exact column_phase_product _ _ _ _ _ _ _ _ _ _ _ _
    callback.2 second traces.1.down traces.2.down

private lemma actual_fed_column_phase
    (localColumn : OneWindowPhase Reference step domain outcome finite one label phase legal
      arithmetic)
    (indices : List (WindowIndex totalBits)) :
    SuffixColumnPhase environment Reference step domain outcome finite one label phase legal
      arithmetic indices := by
  induction indices with
  | nil =>
      exact identity_suffix_phase environment Reference step domain outcome finite one
        label phase legal arithmetic
  | cons index rest tail =>
      exact advance_suffix_phase environment Reference step domain outcome finite one label
        phase legal arithmetic localColumn index rest tail

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
