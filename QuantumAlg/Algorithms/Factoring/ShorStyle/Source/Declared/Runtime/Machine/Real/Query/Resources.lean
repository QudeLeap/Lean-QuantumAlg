/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Query
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Resources

/-! # Exact native events of the actual stored-base Shor member -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {width : Nat}

/-- Both physical peripherals and the single selected query retain the declared source ledger. -/
lemma code_pool_eq (wires : (layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width)) (path : (code wires base).Path) :
    (code wires base).resourcePool path =
      DeclaredSource.eventEnvelope width (2 * width) BitWord.model .empty := by
  let original : Fin (2 ^ width) := ⟨0, by positivity⟩
  let member := DeclaredSource.circuit width (2 * width) original
  have sameTrace : (code wires base).eventTrace path =
      member.eventTrace BitWord.model .empty := by
    change ((unitaryOfEqualWires (layout width) ctx.quantumLayout wires
      (DeclaredSource.initialLayer width (2 * width))).eventTrace BitWord.model .empty ++
        [Resource.Event.oracle (model := model width) .modularExponentiation]) ++
      (unitaryOfEqualWires (layout width) ctx.quantumLayout wires
        (DeclaredSource.readoutLayer width (2 * width))).eventTrace BitWord.model .empty = _
    rw [unitaryOfEqualWires_trace, unitaryOfEqualWires_trace]
    rfl
  change ResourcePool.ofList ((code wires base).eventTrace path) = _
  exact (congrArg (ResourcePool.ofList (model := model width)) sameTrace).trans
    ((UnitaryCircuit.ofList_eventTrace_eq_eventCost member BitWord.model .empty).trans
      (DeclaredSource.circuit_eventCost_eq_envelope width (2 * width) original
        BitWord.model .empty))

/-- At every path of the real query, the original oracle is charged once. -/
lemma code_queries (wires : (layout width).wires = ctx.quantumLayout.wires)
    (base : CInputRef ctx (.unsignedWord width)) (path : (code wires base).Path) :
    ResourcePool.count (model := model width) (.oracle .modularExponentiation)
      ((code wires base).resourcePool path) = 1 := by
  rw [code_pool_eq]
  simp [DeclaredSource.eventEnvelope]

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
