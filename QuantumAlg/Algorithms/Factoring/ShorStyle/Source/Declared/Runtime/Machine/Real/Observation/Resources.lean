/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Observation
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query.Resources

/-! # Native query, Fourier readout and packing ledger for the actual capacity member -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation

open Execution

noncomputable section

variable (ctx : RuntimeCtx .quantum) (width : Nat)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

/-- The actual measured phase record has one binary measurement per phase wire and one paid pack. -/
lemma readout_pool_eq (path : (readoutCode ctx width wires).Path) :
    (readoutCode ctx width wires).resourcePool path =
      (2 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
        (.measurement (2 : ℕ+)) +
      ResourcePool.singleton (model := CapacityQuery.model width)
        (.classicalOperation (.nominalEncoding (.packFiniteBits (2 * width)))) := by
  let measure : Circuit (CapacityQuery.model width) (post ctx width) (post ctx width) :=
    Circuit.measurementSequence (gates := AlgorithmGate.model)
      (oracles := DeclaredSource.model width (2 * width))
      (operations := BitWord.model) (classicalOracles := .empty) (readouts ctx width wires)
  have qubits (item : ZReadout (post ctx width)) (present : item ∈ readouts ctx width wires) :
      ((post ctx width).quantumLayout.wire item.wire).dimension = 2 := by
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp present
    exact readoutDimension ctx width wires index
  have expected := Circuit.measurementSequence_qubit_resourcePool (allowAllocation := true)
    (gates := AlgorithmGate.model)
    (oracles := DeclaredSource.model width (2 * width)) (operations := BitWord.model)
    (classicalOracles := ClassicalOracleModel.empty) (readouts ctx width wires) qubits path.1
  simp only [readouts, List.length_ofFn] at expected
  change ResourcePool.ofList (measure.eventTrace path.1 ++
    [.classicalOperation (.nominalEncoding (.packFiniteBits (2 * width)))]) = _
  rw [ResourcePool.ofList_append]
  change measure.resourcePool path.1 + _ = _
  exact congrArg (fun charged => charged + _) expected

/-- The actual stored-base call, measurements and pack retain the complete native member pool. -/
lemma memberReadout_pool_eq (parameter : CInputRef ctx (ParameterShape width))
    (path : (memberReadout ctx width wires parameter).Path) :
    (memberReadout ctx width wires parameter).resourcePool path =
      DeclaredSource.eventEnvelope width (2 * width) BitWord.model .empty +
        ((2 * width) • ResourcePool.singleton (model := CapacityQuery.model width)
          (.measurement (2 : ℕ+)) +
         ResourcePool.singleton (model := CapacityQuery.model width)
           (.classicalOperation (.nominalEncoding (.packFiniteBits (2 * width))))) := by
  change ResourcePool.ofList ((queryCode ctx width wires parameter).eventTrace path.1 ++
    (readoutCode ctx width wires).eventTrace path.2) = _
  rw [ResourcePool.ofList_append]
  change (queryCode ctx width wires parameter).resourcePool path.1 +
    (readoutCode ctx width wires).resourcePool path.2 = _
  have query : (queryCode ctx width wires parameter).resourcePool path.1 =
      DeclaredSource.eventEnvelope width (2 * width) BitWord.model .empty :=
    CapacityQuery.code_pool_eq (post_layout_wires ctx width wires)
      (.first (liftInput ctx width parameter)) path.1
  exact congrArg₂ (· + ·) query (readout_pool_eq ctx width wires path.2)

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityObservation
