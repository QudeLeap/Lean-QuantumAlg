/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Program.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.ClassicalCoordinates
import all QuantumAlg.Core.Execution.Circuit.Weighted

/-! # Native event allowance of the actual stored-modulus RSA source -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.Source

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler

private abbrev sourceWidth := ShorStyle.Canonical.modulusBits

/-- The actual paid resize reads the borrowed modulus into its scoped sampler cell. -/
def loadEvent (N : Nat) : Resource.Event Model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := Model)
    (.wordResize (arithmeticBits N + 1) (sourceWidth N + 1)))

/-- The fixed event allowance sums the original draw, paid resize, scan and decision. -/
def drawEnvelope (N : Nat) : ResourcePool Model :=
  ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate (execution := Model)
    (.randomBits (residueSamplingBits N)))) +
    ((ResourcePool.singleton (loadEvent N) +
      Proposal.scanEnvelope Model (sourceWidth N) ShorStyle.Canonical.residueProposalCount) +
        Decision.nativeEnvelope Model (sourceWidth N))

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (output : CWriteRef ctx (ParameterShape N))

private lemma body_pool_le (sample : CInputRef ctx (.bits (residueSamplingBits N)))
    (path : (body N modulus sample output).Path) :
    (body N modulus sample output).resourcePool path ≤
      (ResourcePool.singleton (loadEvent N) +
        Proposal.scanEnvelope Model (sourceWidth N) ShorStyle.Canonical.residueProposalCount) +
          Decision.nativeEnvelope Model (sourceWidth N) := by
  have loaded :
      (BitWord.instruction (execution := Model) (loadOp N modulus)).eventTrace path.1.1 =
        [loadEvent N] :=
    BitWord.bitWord_instruction_eventTrace (execution := Model) (loadOp N modulus) path.1.1
  change ResourcePool.ofList
    (((BitWord.instruction (execution := Model) (loadOp N modulus)).eventTrace path.1.1 ++
      (borrowedScan N sample).eventTrace path.1.2) ++
        (decideParameter N output).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append, loaded]
  simp only [ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  exact add_le_add
    (add_le_add le_rfl (Proposal.proposalScan_pool_le (model := Model)
      (Layout.underRead sample (sourceWidth N)) (Layout.shared ctx (sourceWidth N))
      (Layout.scratch ctx (sourceWidth N)) path.1.2))
    (Decision.decision_pool_le (model := Model) (Layout.shared ctx (sourceWidth N))
      (Layout.scratch ctx (sourceWidth N)) (Layout.gcdResultCell ctx (sourceWidth N))
      (Layout.underWrite output (sourceWidth N)) path.2)

/-- Every actual draw path fits the source event envelope with no event charged for the scopes. -/
lemma draw_pool_le (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    (draw N modulus output destination).resourcePool path ≤ drawEnvelope N := by
  let sample := FirstAccepted.cellRead destination
  change ResourcePool.ofList ((PackedSample.draw (model := Model) N destination).eventTrace path.1
    ++ (parameter N modulus sample output).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add
    (PackedSample.packedSample_draw_pool (model := Model) N destination path.1).le
    (body_pool_le N modulus output sample path.2)

/-- The coordinate envelope counts one real borrowed-input instruction in place of the load. -/
lemma drawEnvelope_card : (drawEnvelope N).card = 42 * sourceWidth N + 162 := by
  simp only [drawEnvelope, Multiset.card_add, ResourcePool.singleton, Multiset.card_replicate,
    Proposal.proposalScanEnvelope_card, Decision.decisionNativeEnvelope_card,
    ShorStyle.Canonical.residueProposalCount]
  omega

private lemma drawEnvelope_count_eq_zero (event : Resource.Event Model)
    (other : ∀ label, event ≠ .classicalOperation label) :
    ResourcePool.count event (drawEnvelope N) = 0 := by
  have original :=
    OracleModel.Native.Declared.declared_source_count_eq_zero (model := Model) event other N
  simp only [Retained.nativeEnvelope, ShorStyle.Canonical.Sampler.Program.nativeEnvelope,
    ResourcePool.count_add, Nat.add_eq_zero_iff] at original
  have scan : ResourcePool.count event (Proposal.scanEnvelope Model (sourceWidth N)
      ShorStyle.Canonical.residueProposalCount) = 0 := original.2.1.2
  have decide : ResourcePool.count event
      (Decision.nativeEnvelope Model (sourceWidth N)) = 0 := original.2.2
  simp [drawEnvelope, loadEvent, ResourcePool.count_add, other, eq_comm, scan, decide]

/-- The same paid sampler path charges native classical events and consumes zero quantum time. -/
lemma draw_quantumTime_zero (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    (draw N modulus output destination).quantumTime path = 0 := by
  have duration : ResourcePool.weightedCount Resource.Event.quantumDuration (drawEnvelope N) =
      0 := by
    apply ResourcePool.weightedCount_eq_zero_of_mem
    intro event present
    cases event with
    | classicalOperation _ => rfl
    | classicalQuery _ => rfl
    | preparation _ => rfl
    | measurement _ => rfl
    | gate coord =>
        exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
          (drawEnvelope_count_eq_zero N (.gate coord) (fun _ => by simp)))
    | oracle coord =>
        exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
          (drawEnvelope_count_eq_zero N (.oracle coord) (fun _ => by simp)))
  have bounded := Circuit.depth_le_weightedCount_of_pool_le (draw N modulus output destination)
    Resource.Event.quantumDuration (drawEnvelope N) path (draw_pool_le N modulus output
      destination path)
  exact Nat.eq_zero_of_le_zero (bounded.trans_eq duration)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.Source
