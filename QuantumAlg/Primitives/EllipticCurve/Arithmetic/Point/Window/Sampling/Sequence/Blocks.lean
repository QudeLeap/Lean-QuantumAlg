/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Instrument.Sequence.Blocks

/-! # Full matrix blocks of the literal chronological window circuit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution

attribute [local instance] Classical.decEq

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  (window : WindowIndex totalBits → WindowCircuit ctx operations services) (Reference : Register)

private abbrev WindowStepState :=
  (index : WindowIndex totalBits) → (History : Type) → [Fintype History] →
    State ctx Reference (services.HiddenState × History) →
      State ctx Reference (services.HiddenState × (History × (window index).Path))

private abbrev WindowInputDomain (totalBits : Nat) (ctx : RuntimeCtx .quantum)
    (services : ClassicalOracleModel) (Reference : Register) :=
  WindowIndex totalBits → (History : Type) → [Fintype History] →
    State ctx Reference (services.HiddenState × History) → Prop

variable (step : WindowStepState window Reference)
  (domain : WindowInputDomain totalBits ctx services Reference)

/-- The next local premise is checked on the predicted state with the complete previous path. -/
private def windowSequenceDomain :
    (indices : List (WindowIndex totalBits)) → (History : Type) → [Fintype History] →
      State ctx Reference (services.HiddenState × History) → Prop
  | [], _, _, _ => True
  | index :: rest, History, _, state =>
      domain index History state ∧
        windowSequenceDomain rest (History × (window index).Path) (step index History state)

/-- A property of each actual remaining suffix supplies the full chronological input domain. -/
private lemma window_sequence_domain_of_invariant
    (invariant : List (WindowIndex totalBits) → (History : Type) → [Fintype History] →
      State ctx Reference (services.HiddenState × History) → Prop)
    (ready : ∀ index rest (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      invariant (index :: rest) History state → domain index History state)
    (next : ∀ index rest (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      invariant (index :: rest) History state →
        invariant rest (History × (window index).Path) (step index History state))
    (indices : List (WindowIndex totalBits)) :
    ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      invariant indices History state → windowSequenceDomain window Reference step domain
        indices History state := by
  induction indices with
  | nil => exact fun _ _ _ _ => trivial
  | cons index rest ih =>
      intro History _ state valid
      exact ⟨ready index rest History state valid,
        ih (History × (window index).Path) (step index History state)
          (next index rest History state valid)⟩

/-- Only the genuine typed path reassociation is applied between adjacent local matrices. -/
private def windowSequenceMatrices :
    (indices : List (WindowIndex totalBits)) → (History : Type) → [Fintype History] →
      State ctx Reference (services.HiddenState × History) →
        (Store ctx × (services.HiddenState × (History × (sequenceCode window indices).Path))) →
          HilbertOperator (ctx.register.prod Reference)
  | [], History, _, state => fun returned =>
      ((state.mapClassical (fun entry : Store ctx × (services.HiddenState × History) =>
        (entry.1, (entry.2.1, (entry.2.2, ()))))).block returned).matrix
  | index :: rest, History, _, state =>
      Instrument.sequenceBlocks (window index) (sequenceCode window rest) Reference
        (windowSequenceMatrices rest (History × (window index).Path) (step index History state))

variable (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)
  (localLaw : ∀ index (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)), domain index History state →
      ∀ returned, (((window index).execute environment Reference state).block returned).matrix =
        ((step index History state).block returned).matrix)

include localLaw in
private lemma window_sequence_matrices (indices : List (WindowIndex totalBits)) :
    ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      windowSequenceDomain window Reference step domain indices History state →
      (fun returned =>
        (((sequenceCode window indices).execute environment Reference state).block
          returned).matrix) =
        windowSequenceMatrices window Reference step indices History state := by
  induction indices with
  | nil =>
      intro History _ state _
      simp only [sequenceCode, windowSequenceMatrices]
      rw [Circuit.execute_id_mapClassical]
      exact congrArg (fun current : State ctx Reference (services.HiddenState × (History × Unit)) =>
        fun returned => (current.block returned).matrix)
        (ExecutionState.executionState_mapClassical_congr state rfl)
  | cons index rest induction =>
      intro History _ state valid
      have first : (window index).execute environment Reference state = step index History state :=
        ExecutionState.ext fun returned =>
          DensityOperator.ext (localLaw index History state valid.1 returned)
      have tail := induction (History × (window index).Path) (step index History state) valid.2
      exact Instrument.sequenceBlocks_actual (window index) (sequenceCode window rest)
        environment Reference state (step index History state) first _ tail

include localLaw in
/-- Both arithmetic backends consume one complete matrix fold in the same actual schedule. -/
lemma chronological_sequence_matrices (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (valid : windowSequenceDomain window Reference step domain (schedule totalBits) History
      state) :
    (fun returned =>
      (((sequenceCode window (schedule totalBits)).execute environment Reference state).block
        returned).matrix) =
      windowSequenceMatrices window Reference step (schedule totalBits) History state :=
  window_sequence_matrices window Reference step domain environment localLaw
    (schedule totalBits) History state valid

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
