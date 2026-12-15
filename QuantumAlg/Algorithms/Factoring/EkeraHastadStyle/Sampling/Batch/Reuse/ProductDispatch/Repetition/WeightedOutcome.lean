/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.MeasuredSuffix
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Selected
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Born.Weights
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed.Frame
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement

/-! # Original state-weighted outcome law of the actual literal chronological round -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
namespace Repetition

open Execution ShortDLP.CompiledMAU
open scoped BigOperators

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

private lemma sumByReadout {Basis Outcome : Type} [Fintype Basis] [Fintype Outcome]
    (decision : DecidableEq Outcome) (readout : Basis → Outcome)
    (value : Basis → ℂ) (weight : Outcome → ℂ) :
    (∑ basis : Basis, weight (readout basis) * value basis) =
      ∑ outcome : Outcome, weight outcome *
        ∑ basis : Basis, @ite ℂ (readout basis = outcome)
          (decision (readout basis) outcome) (value basis) 0 := by
  symm
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {ctx : RuntimeCtx .quantum} (N : Nat) (wires : BankWires N ctx)

/-- Actual measured outcomes preserve the original conditional law and every reference entry. -/
lemma round_weighted_outcome_reference {previousShape : CShape}
    (parameter : Parameter N ctx) (previous : CInputRef ctx previousShape)
    (cells : Readouts N ctx) (destination : Packed N ctx)
    (distinct : Function.Injective (fun index => (cells index).key))
    (cellsSeparate : ∀ index, (cells index).key ∉
      (CInputRef.product parameter previous).storageKeys)
    (resultSeparate : destination.key ∉ (CInputRef.product parameter previous).storageKeys)
    (environment : RuntimeRound.Fixed.model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (RuntimeRound.Fixed.model.HiddenState × History))
    (seeded : BasisSeeded.Holds (start N wires) state)
    (weight : (CShape.product (ParameterShape N) previousShape).Value →
      (ProductDispatch.packedShape N).Value → ℂ)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((round N wires parameter cells destination).execute environment Reference state)
      (fun entry _ => weight (entry.1.read (.product parameter previous))
        (entry.1.read (.storage destination.toCStorageRef))) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ outcome : Fin (measurementBits N) → Bool,
          Complex.ofReal
            (((ShortDLP.measurement (registerParameters
              (shortLogBits N) (tradeoffBits N) (arithmeticBits N))).outcomePMF
                (ShortDLP.CompiledMAU.evolvedState
                  (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
                  (parameterUnit (entry.1.read parameter))
                  (parameterTarget (entry.1.read parameter))) outcome).toReal) *
            weight (entry.1.read (.product parameter previous)) (.bits outcome))
        leftRef rightRef := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let prior := CInputRef.product parameter previous
  let source (store : Store ctx) := ShortDLP.CompiledMAU.evolvedState m ell width N
    (parameterUnit (store.read parameter)) (parameterTarget (store.read parameter))
  let measurement := ShortDLP.measurement (registerParameters m ell width)
  let inputWeight := fun store : Store ctx =>
    ∑ outcome : Fin (measurementBits N) → Bool,
      (((measurement.outcomePMF (source store)) outcome).toReal : ℂ) *
        weight (store.read prior) (.bits outcome)
  let packedWeight := fun store : Store ctx => fun basis : ctx.register.Index =>
    weight ((onPacked N wires cells destination store basis).read prior)
      ((onPacked N wires cells destination store basis).read (.storage destination.toCStorageRef))
  let coefficient (store : Store ctx) :=
    (state.filterClassical (fun entry => entry.1 = store)).quantumMarginal.matrix
      (start N wires, leftRef) (start N wires, rightRef)
  have measured := round_referenceFiberSum N wires parameter cells destination environment state
    (fun store => weight (store.read prior) (store.read (.storage destination.toCStorageRef)))
    leftRef rightRef
  have selected := selected_source_fiber N wires parameter environment state seeded
    packedWeight leftRef rightRef
  have before :
      ExecutionState.referenceFiberSum state (fun entry _ => inputWeight entry.1) leftRef rightRef =
        ∑ original : Store ctx, inputWeight original * coefficient original := by
    refine (BasisSeeded.fiber_store_blocks state
      (fun store _ => inputWeight store) leftRef rightRef).trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro original _
    rw [← Finset.mul_sum]
    exact congrArg (fun value : ℂ => inputWeight original * value)
      (BasisSeeded.reference_entry (start N wires) state seeded original leftRef rightRef)
  refine measured.trans (selected.trans (Eq.trans ?_ before.symm))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro original _
  let readout (basis : ctx.register.Index) :=
    measurement.readout (RuntimePlacement.basisEquiv m ell width wires basis)
  let amplitude (basis : ctx.register.Index) :=
    ‖sourceAmplitude N wires (original.read parameter) basis‖ ^ 2
  have packed (basis : ctx.register.Index) :
      packedWeight original basis = weight (original.read prior) (.bits (readout basis)) :=
    congrArg₂ weight
      (RuntimeRound.shortDLP_runtimePacked_read_preserved m ell width wires cells destination prior
        cellsSeparate resultSeparate original basis)
      (RuntimeRound.shortDLP_runtimePacked_output m ell width wires cells destination distinct
        original basis)
  have terms :
      (∑ basis : ctx.register.Index, packedWeight original basis *
        ((amplitude basis : ℂ) * coefficient original)) =
      (∑ basis : ctx.register.Index,
        weight (original.read prior) (.bits (readout basis)) * (amplitude basis : ℂ)) *
          coefficient original := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro basis _
    rw [packed, mul_assoc]
  refine terms.trans (congrArg (fun value : ℂ => value * coefficient original) ?_)
  refine (sumByReadout Fintype.decidablePiFintype readout
    (fun basis => (amplitude basis : ℂ))
    (fun outcome => weight (original.read prior) (.bits outcome))).trans ?_
  apply Finset.sum_congr rfl
  intro outcome _
  have probability :
      (∑ basis : ctx.register.Index,
        if readout basis = outcome then (amplitude basis : ℂ) else 0) =
      (((measurement.outcomePMF (source original)) outcome).toReal : ℂ) := by
    have castSum :
        (∑ basis : ctx.register.Index,
          if readout basis = outcome then (amplitude basis : ℂ) else 0) =
        ((∑ basis : ctx.register.Index,
          if readout basis = outcome then amplitude basis else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro basis _
      by_cases chosen : readout basis = outcome
      · simp only [chosen, ite_true]
      · simp only [chosen, ite_false, Complex.ofReal_zero]
    exact castSum.trans (congrArg Complex.ofReal
      (RuntimePlacement.shortDLP_runtimeBorn_outcome_weight m ell width wires N
        (parameterUnit (original.read parameter)) (parameterTarget (original.read parameter))
        outcome))
  exact (congrArg (fun value : ℂ => weight (original.read prior) (.bits outcome) * value)
    probability).trans (mul_comm _ _)

end

end Repetition
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeBatchReuse.ProductDispatch
