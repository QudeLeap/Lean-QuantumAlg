/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Compatibility.Selected
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Placement

/-!
# All syntactic paths of the physical Shor query retain the original event list

The earlier selection recorded the full parameter. The physical word records
its base. Every possible physical word has an original parameter with that
base, and the labels match for every old choice of factor tag and payload.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

variable {N : Nat} {ctx : RuntimeCtx .quantum}

/-- A complete parameter with a given base, used for comparison of syntactic paths. -/
private def parameterWithBase (word : Fin (2 ^ modulusBits N)) :
    (ParameterShape (modulusBits N)).Value :=
  .product (.unsignedWord word) (.product (.bit false) (.unsignedWord ⟨0, Nat.two_pow_pos _⟩))

/-- The physical query path indexed by the old parameter has exactly the old native event list. -/
lemma original_parameter_path_events (same : ctx.quantumWires = (Runtime.layout N).wires)
    (input : CInputRef ctx (ParameterShape (modulusBits N)))
    (value : (ParameterShape (modulusBits N)).Value) :
    (code (originalBankWires same) (.first input)).eventTrace
        (((), Runtime.selectedBase (N := N) value), ()) =
      (Runtime.member N same value).eventTrace BitWord.model .empty := by
  refine (code_eventTrace (originalBankWires same) (.first input) _).trans ?_
  exact (unitaryOfEqualWires_trace (Runtime.layout N) ctx.quantumLayout
    (Runtime.memberWires N same)
    (DeclaredSource.circuit (modulusBits N) (phaseBits N) (Runtime.selectedBase (N := N) value))
    BitWord.model .empty).symm

/-- Every physical syntactic path has an original complete parameter with the same event list. -/
lemma original_events_cover_physical_paths (same : ctx.quantumWires = (Runtime.layout N).wires)
    (input : CInputRef ctx (ParameterShape (modulusBits N)))
    (selected : (code (originalBankWires same) (.first input)).Path) :
    ∃ value : (ParameterShape (modulusBits N)).Value,
      (code (originalBankWires same) (.first input)).eventTrace selected =
        (Runtime.member N same value).eventTrace BitWord.model .empty := by
  rcases selected with ⟨⟨⟨⟩, word⟩, ⟨⟩⟩
  let value := parameterWithBase (N := N) word
  have base : Runtime.selectedBase (N := N) value = word := by
    apply Fin.ext
    rfl
  refine ⟨value, ?_⟩
  exact base ▸ original_parameter_path_events same input value

/-- The replaced selection preserves the original independent pool on every physical path. -/
lemma original_physical_query_pool (same : ctx.quantumWires = (Runtime.layout N).wires)
    (input : CInputRef ctx (ParameterShape (modulusBits N)))
    (selected : (code (originalBankWires same) (.first input)).Path) :
    (code (originalBankWires same) (.first input)).resourcePool selected =
      DeclaredSource.eventEnvelope (modulusBits N) (phaseBits N) BitWord.model .empty := by
  obtain ⟨value, events⟩ := original_events_cover_physical_paths same input selected
  change ResourcePool.ofList ((code (originalBankWires same) (.first input)).eventTrace selected)
    = _
  rw [events]
  exact (UnitaryCircuit.ofList_eventTrace_eq_eventCost
    (Runtime.member N same value) BitWord.model .empty).trans
      ((Runtime.member_eventCost N same value).trans
        (DeclaredSource.circuit_eventCost_eq_envelope (modulusBits N) (phaseBits N)
          (Runtime.selectedBase (N := N) value) BitWord.model .empty))

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
