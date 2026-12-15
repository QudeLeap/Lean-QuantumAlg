/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-! # Actual paid group dispatch reuses its existing result and operand cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]
    {gates : GateModel} {oracles : OracleModel} {ctx : RuntimeCtx .quantum}

local notation "m" => ExecutionModel.quantum gates oracles BitWord.model
  (ClassicalFiniteGroupOracle.model G)

private lemma groupOperand_resident_le (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G)) (output : CWriteRef ctx .bit)
    (path : (groupOperand (gates := gates) (oracles := oracles) operand operation output).Path) :
    (groupOperand (gates := gates) (oracles := oracles) operand operation output).peakResidentSpace
      path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visit present
  have exactVisits : (groupOperand (gates := gates) (oracles := oracles) operand operation
      output).visitedContexts path = [ctx] :=
    Circuit.switch_visitedContexts (model := m) (allowAllocation := true) operand
      (fun index => groupQuery (operation index) output) path
  rw [exactVisits] at present
  exact (List.mem_singleton.mp present) ▸ le_rfl

private lemma groupPower_resident_le (generator : CInputRef ctx (.finite (cardinality G)))
    (bit : CInputRef ctx .bit) (output : CWriteRef ctx .bit)
    (path : (groupPowerStep (gates := gates) (oracles := oracles) generator bit output).Path) :
    (groupPowerStep (gates := gates) (oracles := oracles) generator bit output).peakResidentSpace
      path ≤ ctx.residentSpace := by
  let square := groupQuery (gates := gates) (oracles := oracles) (G := G) .square output
  let multiply := groupOperand (gates := gates) (oracles := oracles)
    generator Query.multiplyRight output
  let idle := Circuit.id (model := m) (allowAllocation := true) ctx
  let choose := Circuit.ifBit bit multiply idle
  refine (Circuit.peakResidentSpace_seq square choose path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_classicalQuery _ path.1).le
  · cases path.2 with
    | inl active => exact groupOperand_resident_le generator Query.multiplyRight output active
    | inr _ => exact (SpacePool.max_zero _).le

/-- Square/multiply and equality consume shared cells throughout the actual group-service path. -/
lemma groupCheck_resident_le {width : Nat}
    (generator target : CInputRef ctx (.finite (cardinality G)))
    (candidate : CInputRef ctx (.unsignedWord width)) (output : CWriteRef ctx .bit)
    (path : (groupCheck (gates := gates) (oracles := oracles)
      generator target candidate output).Path) :
    (groupCheck (gates := gates) (oracles := oracles)
      generator target candidate output).peakResidentSpace path ≤ ctx.residentSpace := by
  let reset := groupQuery (gates := gates) (oracles := oracles) (G := G) .reset output
  let round index := groupPowerStep (gates := gates) (oracles := oracles) generator
    (.wordBitGet candidate index) output
  let powered := Circuit.forRange width round
  let compare := groupOperand (gates := gates) (oracles := oracles) target Query.equals output
  refine (Circuit.peakResidentSpace_seq reset (powered.seq compare) path).le.trans
    (SpacePool.max_le (Circuit.peakResidentSpace_classicalQuery _ path.1).le ?_)
  refine (Circuit.peakResidentSpace_seq powered compare path.2).le.trans (SpacePool.max_le ?_ ?_)
  · exact Circuit.forRange_resident_le width round _ le_rfl
      (fun index => groupPower_resident_le generator (.wordBitGet candidate index) output) path.2.1
  · exact groupOperand_resident_le target Query.equals output path.2.2

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
