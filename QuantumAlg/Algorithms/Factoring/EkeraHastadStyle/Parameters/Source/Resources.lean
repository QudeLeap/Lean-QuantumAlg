/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source.Runtime
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-!
# Event accounting for the paid source reading the caller's actual modulus

The one paid resize replaces the literal modulus loader. The native random
draw, proposal scan, and final parameter decision use their original allowances.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource

open Execution ClassicalRoutines
open ShorStyle.Canonical.Sampler

noncomputable section

variable (oracle : OracleModel)

local notation "SamplerModel" => StoredTarget.targetModel oracle

/-- The actual resize operation reads the borrowed arithmetic-width modulus. -/
def loaderEvent (N : Nat) : Resource.Event SamplerModel :=
  .classicalOperation (BitWord.selectedCoordinate (execution := SamplerModel)
    (.wordResize (arithmeticBits N + 1) (modulusBits N + 1)))

private abbrev remainingEvents (N : Nat) : ResourcePool SamplerModel :=
  Proposal.scanEnvelope SamplerModel (modulusBits N) residueProposalCount +
    Decision.nativeEnvelope SamplerModel (modulusBits N)

/-- One native draw and resize, and the original paid scan and decision. -/
def drawEventBudget (N : Nat) : ResourcePool SamplerModel :=
  ResourcePool.singleton (.classicalOperation
    (BitWord.selectedCoordinate (execution := SamplerModel) (.randomBits (residueSamplingBits N))))
    + (ResourcePool.singleton (loaderEvent oracle N) + remainingEvents oracle N)

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (output : CWriteRef ctx (ParameterShape N))

private lemma parameter_pool_le (sample : CInputRef ctx (.bits (residueSamplingBits N)))
    (path : (parameter oracle N modulus sample output).Path) :
    (parameter oracle N modulus sample output).resourcePool path ≤
      ResourcePool.singleton (loaderEvent oracle N) + remainingEvents oracle N := by
  let load := BitWord.instruction (execution := SamplerModel) (loadOp N modulus)
  let scan := borrowedScan oracle N sample
  let choose := decideParameter oracle N output
  have scanned := Proposal.proposalScan_pool_le (model := SamplerModel)
    (Layout.underRead sample (modulusBits N))
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N)) path.1.2
  have decided := Decision.decision_pool_le (model := SamplerModel)
    (Layout.shared ctx (modulusBits N)) (Layout.scratch ctx (modulusBits N))
    (Layout.gcdResultCell ctx (modulusBits N)) (Layout.underWrite output (modulusBits N)) path.2
  have loaded : load.resourcePool path.1.1 = ResourcePool.singleton (loaderEvent oracle N) := by
    change ResourcePool.ofList (load.eventTrace path.1.1) = _
    rw [BitWord.bitWord_instruction_eventTrace]
    rfl
  change ResourcePool.ofList ((load.eventTrace path.1.1 ++ scan.eventTrace path.1.2) ++
    choose.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  change (load.resourcePool path.1.1 + scan.resourcePool path.1.2) +
    choose.resourcePool path.2 ≤ _
  rw [loaded, add_assoc]
  exact add_le_add le_rfl (add_le_add scanned decided)

/-- All actual paths meet the independently stated component allowance. -/
lemma draw_pool_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw oracle N modulus output destination).Path) :
    (draw oracle N modulus output destination).resourcePool path ≤ drawEventBudget oracle N := by
  let random := PackedSample.draw (model := SamplerModel) N destination
  let prepared := parameter oracle N modulus (FirstAccepted.cellRead destination) output
  have generated := (PackedSample.packedSample_draw_pool
    (model := SamplerModel) N destination path.1).le
  have parameters := parameter_pool_le oracle N modulus output
    (FirstAccepted.cellRead destination) path.2
  change ResourcePool.ofList (random.eventTrace path.1 ++ prepared.eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add generated parameters

/-- Arbitrary source durations are charged by the actual selected native event pool. -/
lemma draw_depth_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (duration : Resource.Event SamplerModel → Nat)
    (path : (draw oracle N modulus output destination).Path) :
    (draw oracle N modulus output destination).depth duration path ≤
      ResourcePool.weightedCount duration (drawEventBudget oracle N) :=
  Circuit.depth_le_weightedCount_of_pool_le _ duration _ path
    (draw_pool_le oracle N modulus output destination path)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.StoredSource
