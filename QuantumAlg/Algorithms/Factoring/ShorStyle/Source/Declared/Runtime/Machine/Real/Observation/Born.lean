/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Readout
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Probability.Weights
import all QuantumAlg.Core.Execution.Reference.Observation
import all QuantumAlg.Core.Execution.Basis.Seeded.Observation
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Store

/-!
# Conditional Born law for the actual capacity member

The sampled, stored base selects the native query operator on the prepared
bank. The finite phase readouts produce that member's original Born law,
including each coefficient of the external Reference.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private abbrev baseInput (parameter : CInputRef ctx (ParameterShape width)) :
    CInputRef (post ctx width) (.unsignedWord width) :=
  .first (liftInput ctx width parameter)

private abbrev actualWord (parameter : CInputRef ctx (ParameterShape width))
    (store : Store (post ctx width)) : Fin (2 ^ width) :=
  (CapacityQuery.descriptor (post_layout_wires ctx width wires)
    (baseInput ctx width parameter)).readWord store

private lemma query_seed_entry {N : Nat} (bounds : RegisterBounds N width)
    (parameter : CInputRef ctx (ParameterShape width))
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (post ctx width) Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds (post ctx width).quantumLayout.zeroLabel state)
    (original : Store (post ctx width)) (left right : (post ctx width).register.Index)
    (leftRef rightRef : Reference.Index) :
    (((queryCode ctx width wires parameter).execute
      (CapacityQuery.environment bounds) Reference state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      (DeclaredSource.evolvedState bounds (2 * width)
        (actualWord ctx width wires parameter original)).normalized
          (CapacityQuery.binaryIndex (post_layout_wires ctx width wires) left) *
        (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          ((post ctx width).quantumLayout.zeroLabel, leftRef)
          ((post ctx width).quantumLayout.zeroLabel, rightRef) *
        star ((DeclaredSource.evolvedState bounds (2 * width)
          (actualWord ctx width wires parameter original)).normalized
            (CapacityQuery.binaryIndex (post_layout_wires ctx width wires) right)) := by
  let same := post_layout_wires ctx width wires
  let base := baseInput ctx width parameter
  let environment := CapacityQuery.environment bounds
  let operator := CapacityQuery.operator same base environment
  have law := CapacityQuery.code_record same base environment Reference state (fun _ _ => trivial)
  have actual := Circuit.unitaryRecord_store_matrix (queryCode ctx width wires parameter)
    operator (CapacityQuery.path same base) environment state law original
  rw [actual]
  refine (BasisSeeded.unitary_entry (post ctx width).quantumLayout.zeroLabel
    state seeded (operator original) original left right leftRef rightRef).trans ?_
  rw [show operator original = CapacityQuery.operator same base environment original from rfl,
    CapacityQuery.operator_zero_amplitude same bounds base original left,
    CapacityQuery.operator_zero_amplitude same bounds base original right]

/-- Conditional phase weights of the actual selected member for preserved Store weights. -/
lemma member_outcome_reference {N : Nat} (bounds : RegisterBounds N width)
    (parameter : CInputRef ctx (ParameterShape width))
    (readWeight : Store (post ctx width) → ℂ)
    (stable : ∀ store basis,
      readWeight (packedStore ctx width wires store basis) = readWeight store)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (post ctx width) Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds (post ctx width).quantumLayout.zeroLabel state)
    (outcome : Fin (2 * width) → Bool) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((memberReadout ctx width wires parameter).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => readWeight entry.1 *
        (if entry.1.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
        then 1 else 0)) leftRef rightRef =
      ∑ original : Store (post ctx width),
        (readWeight original * ((DeclaredSource.outcomePMF bounds (2 * width)
          (actualWord ctx width wires parameter original) outcome).toReal : ℂ)) *
          (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
            ((post ctx width).quantumLayout.zeroLabel, leftRef)
            ((post ctx width).quantumLayout.zeroLabel, rightRef) := by
  let observed := fun store : Store (post ctx width) => readWeight store *
    (if store.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
      then (1 : ℂ) else 0)
  let selected := queryCode ctx width wires parameter
  let environment := CapacityQuery.environment bounds
  let executed := selected.execute environment Reference state
  let label := CapacityQuery.binaryIndex (post_layout_wires ctx width wires)
  let measurement := OrderFinding.Native.measurement (2 * width) width
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) selected
    (readoutCode ctx width wires) state observed leftRef rightRef).trans ?_
  refine (readout_reference ctx width wires environment executed observed leftRef rightRef).trans ?_
  let weight := fun original (basis : (post ctx width).register.Index) =>
    readWeight original * (if measurement.readout (label basis) = outcome then (1 : ℂ) else 0)
  have agrees (original : Store (post ctx width)) (basis : (post ctx width).register.Index) :
      observed (packedStore ctx width wires original basis) = weight original basis := by
    dsimp only [observed, weight]
    rw [stable, packed_source ctx width wires]
    exact congrArg (fun coefficient : ℂ => readWeight original * coefficient)
      (bits_indicator (2 * width) (measurement.readout (label basis)) outcome)
  simp only [agrees]
  rw [BasisSeeded.fiber_store_blocks, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro original _
  let source := DeclaredSource.evolvedState bounds (2 * width)
    (actualWord ctx width wires parameter original)
  let coefficient :=
    (state.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
    ((post ctx width).quantumLayout.zeroLabel, leftRef)
    ((post ctx width).quantumLayout.zeroLabel, rightRef)
  have terms :
      (∑ basis : (post ctx width).register.Index, weight original basis *
        (executed.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
          (basis, leftRef) (basis, rightRef)) =
      ∑ basis : (post ctx width).register.Index,
        (if measurement.readout (label basis) = outcome then (1 : ℂ) else 0) *
          (((‖source.normalized (label basis)‖ ^ 2 : ℝ) : ℂ) *
            (readWeight original * coefficient)) := by
    apply Finset.sum_congr rfl
    intro basis _
    change weight original basis *
      (((queryCode ctx width wires parameter).execute environment Reference state).filterClassical
        (fun entry => entry.1 = original)).quantumMarginal.matrix
          (basis, leftRef) (basis, rightRef) = _
    rw [query_seed_entry ctx width wires bounds parameter state seeded]
    have scalar := congrArg (fun value : ℂ => weight original basis * value)
      (source_weight (source.normalized (label basis)) coefficient)
    refine scalar.trans ?_
    dsimp only [weight]
    ring
  refine terms.trans
    ((weighted_fiber _ _ _ (readWeight original * coefficient)).trans ?_)
  have reindex := label.sum_comp (fun basis =>
    if measurement.readout basis = outcome then ‖source.normalized basis‖ ^ 2 else 0)
  have mass := reindex.trans (TerminalZMeasure.outcomePMF_toReal measurement source outcome).symm
  calc
    _ = ((measurement.outcomePMF source outcome).toReal : ℂ) *
        (readWeight original * coefficient) :=
      congrArg (fun value : ℝ => (value : ℂ) * (readWeight original * coefficient)) mass
    _ = _ := by
      change ((measurement.outcomePMF source outcome).toReal : ℂ) *
        (readWeight original * coefficient) =
        readWeight original * ((measurement.outcomePMF source outcome).toReal : ℂ) * coefficient
      ring

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
