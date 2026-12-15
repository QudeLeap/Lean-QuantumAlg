/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation.Allocated
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Capacity.Draw

/-!
# The genuine uniform capacity draw and its conditional phase observation

The paid draw, sampler, stored-base query, finite readouts and final
packing belong to the same actual circuit. The observed Store and
Reference matrix determine the joint outcome coefficients.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

/-- Exact uniform and conditional weights on the actual observation's full Reference blocks. -/
lemma code_outcome_reference {N : Nat} (bounds : RegisterBounds N width)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sample : CWriteRef ctx (Sampler.Capacity.SampleShape width))
    (parameter : CWriteRef ctx (ParameterShape width))
    {shape : CShape} (observed : CInputRef ctx shape) (weight : shape.Value → ℂ)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((CapacityQuery.model width).HiddenState × History))
    (seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (outcome : Fin (2 * width) → Bool) (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((code ctx width wires modulus sample parameter).execute
        (CapacityQuery.environment bounds) Reference state)
      (fun entry _ => weight (entry.1.read (liftInput ctx width observed)) *
        (if entry.1.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
          then 1 else 0)) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => ∑ raw : Fin (2 ^ (residueProposalCount * width)),
          let selected := Sampler.Capacity.drawnStore (model := CapacityQuery.model width)
            modulus sample parameter entry.1 raw
          (((2 ^ (residueProposalCount * width) : Nat) : ℝ)⁻¹ : ℂ) *
            (weight (selected.read observed) * ((DeclaredSource.outcomePMF bounds (2 * width)
              (parameterBase (selected.read (FirstAccepted.cellRead parameter)))
              outcome).toReal : ℂ))) leftRef rightRef := by
  let environment := CapacityQuery.environment bounds
  let sampleCode := Sampler.Capacity.draw (model := CapacityQuery.model width)
    modulus sample parameter
  let sampled := sampleCode.execute environment Reference state
  let parameterInput := FirstAccepted.cellRead parameter
  have before := Sampler.Capacity.draw_seeded (environment := environment)
    modulus sample parameter ctx.quantumLayout.zeroLabel state seeded
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) sampleCode
    ((allocate ctx width).seq (memberReadout ctx width wires parameterInput)) state
    (fun store => weight (store.read (liftInput ctx width observed)) *
      (if store.read (FirstAccepted.cellRead (phaseRef ctx width)) = .bits outcome
        then 1 else 0)) leftRef rightRef).trans ?_
  refine (allocated_outcome_reference ctx width wires bounds parameterInput observed weight
    sampled before outcome leftRef rightRef).trans ?_
  exact Sampler.Capacity.draw_reference (environment := environment) modulus sample parameter
    state (fun store _ => weight (store.read observed) *
      ((DeclaredSource.outcomePMF bounds (2 * width)
        (parameterBase (store.read parameterInput)) outcome).toReal : ℂ)) leftRef rightRef

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
