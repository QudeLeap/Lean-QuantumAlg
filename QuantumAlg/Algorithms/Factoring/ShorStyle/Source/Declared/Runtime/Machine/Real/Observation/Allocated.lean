/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Born
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialization.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Observation
import all QuantumAlg.Core.Execution.Reference.Observation

/-!
# Actual lowered capacity readout beneath its retained allocations

The real retained heads preserve the prepared zero basis and all earlier
classical reads. The conditional Born coefficient uses exactly the word
decoded from the already stored query parameter.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private abbrev retainPhase : Circuit (CapacityQuery.model width) ctx (packedContext ctx width) :=
  .retain (model := CapacityQuery.model width) ctx ctx.canonicalFreshKey
    (.bits (2 * width)) ctx.canonicalFreshKey_fresh

private abbrev retainCells : Circuit (CapacityQuery.model width) (packedContext ctx width)
    (post ctx width) :=
  MeasurementCells.allocate (model := CapacityQuery.model width)
    (packedContext ctx width) 2 (2 * width)

private lemma allocate_seeded {Reference : Register} {History : Type} [Fintype History]
    (environment : (CapacityQuery.model width).Environment)
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state) :
    BasisSeeded.Holds (post ctx width).quantumLayout.zeroLabel
      ((allocate ctx width).execute environment Reference state) := by
  have retained := BasisSeeded.retain (environment := environment)
    (model := CapacityQuery.model width) ctx.quantumLayout.zeroLabel state seeded
    ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh
  have cells := MeasurementCells.allocate_seeded (environment := environment)
    (model := CapacityQuery.model width) (packedContext ctx width) 2 (2 * width)
    (packedContext ctx width).quantumLayout.zeroLabel
    ((retainPhase ctx width).execute environment Reference state) retained
  rw [cells_basis_zero] at cells
  exact BasisSeeded.seq (environment := environment) (retainPhase ctx width)
    (retainCells ctx width) (post ctx width).quantumLayout.zeroLabel state cells

private lemma allocate_reference_input (environment : (CapacityQuery.model width).Environment)
    {shape : CShape} (observed : CInputRef ctx shape)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (weight : shape.Value → ℂ) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum ((allocate ctx width).execute environment Reference state)
      (fun entry _ => weight (entry.1.read (liftInput ctx width observed))) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (entry.1.read observed)) leftRef rightRef := by
  have sequence := Circuit.referenceFiberSum_execute_seq (environment := environment)
    (retainPhase ctx width) (retainCells ctx width) state
    (fun store => weight (store.read (liftInput ctx width observed))) leftRef rightRef
  have retained := Circuit.referenceFiberSum_execute_retain_input (environment := environment)
    (gates := AlgorithmGate.model) (oracles := DeclaredSource.model width (2 * width))
    (operations := BitWord.model) (classicalOracles := .empty)
    observed ctx.canonicalFreshKey (.bits (2 * width)) ctx.canonicalFreshKey_fresh
    state weight leftRef rightRef
  have cells := MeasurementCells.allocate_referenceFiberSum_input (environment := environment)
    (gates := AlgorithmGate.model) (oracles := DeclaredSource.model width (2 * width))
    (operations := BitWord.model) (classicalOracles := .empty)
    (observed.underRetained ctx.canonicalFreshKey (.bits (2 * width))
      ctx.canonicalFreshKey_fresh) 2 (2 * width)
    ((retainPhase ctx width).execute environment Reference state) weight leftRef rightRef
  exact sequence.trans (cells.trans retained)

/-- The nominal width fully preserves the raw base read from this actual parameter. -/
def parameterBase {width : Nat} (parameter : (ParameterShape width).Value) : Fin (2 ^ width) :=
  ⟨parameter.first.toNat, parameter.first.toNat_lt⟩

private lemma actualWord_parameter (parameter : CInputRef ctx (ParameterShape width))
    (store : Store (post ctx width)) :
    actualWord ctx width wires parameter store =
      parameterBase (store.read (liftInput ctx width parameter)) := by
  let base := baseInput ctx width parameter
  let same := post_layout_wires ctx width wires
  have loaded := congrArg CShape.Value.toNat (CapacityQuery.invoke_read_base same base store)
  apply Fin.ext
  change ((CapacityQuery.descriptor same base).readWord store).val =
    (store.read (liftInput ctx width parameter)).first.toNat
  exact loaded

/-- The real allocation, query and measurements retain older data jointly with the Born outcome. -/
lemma allocated_outcome_reference {N : Nat} (bounds : RegisterBounds N width)
    (parameter : CInputRef ctx (ParameterShape width))
    {shape : CShape} (observed : CInputRef ctx shape) (weight : shape.Value → ℂ)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (outcome : Fin (2 * width) → Bool) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      (((allocate ctx width).seq (memberReadout ctx width wires parameter)).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => weight (entry.1.read (liftInput ctx width observed)) *
        (if entry.1.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
          then 1 else 0)) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (entry.1.read observed) *
          ((DeclaredSource.outcomePMF bounds (2 * width)
            (parameterBase (entry.1.read parameter)) outcome).toReal : ℂ)) leftRef rightRef := by
  let environment := CapacityQuery.environment bounds
  let initialized := (allocate ctx width).execute environment Reference state
  let readWeight := fun store : Store (post ctx width) =>
    weight (store.read (liftInput ctx width observed))
  have initialSeed := allocate_seeded ctx width environment state seeded
  have sequence := Circuit.referenceFiberSum_execute_seq (environment := environment)
    (allocate ctx width) (memberReadout ctx width wires parameter) state
    (fun store => readWeight store *
      (if store.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
      then 1 else 0)) leftRef rightRef
  have born := member_outcome_reference ctx width wires bounds parameter readWeight
    (fun store basis => congrArg weight (packed_lift_read ctx width wires observed store basis))
    initialized initialSeed outcome leftRef rightRef
  simp only [actualWord_parameter] at born
  have regrouped := BasisSeeded.referenceFiberSum_seed _ initialized initialSeed
    (fun store => readWeight store * ((DeclaredSource.outcomePMF bounds (2 * width)
      (parameterBase (store.read (liftInput ctx width parameter))) outcome).toReal : ℂ))
    leftRef rightRef
  have allocated := allocate_reference_input ctx width environment (.product observed parameter)
    state (fun value => weight value.first * ((DeclaredSource.outcomePMF bounds (2 * width)
      (parameterBase value.second) outcome).toReal : ℂ)) leftRef rightRef
  have productLift : liftInput ctx width (.product observed parameter) =
      .product (liftInput ctx width observed) (liftInput ctx width parameter) :=
    MeasurementCells.liftInput_product 2 _ _ _
  rw [productLift] at allocated
  exact sequence.trans (born.trans (regrouped.symm.trans allocated))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
