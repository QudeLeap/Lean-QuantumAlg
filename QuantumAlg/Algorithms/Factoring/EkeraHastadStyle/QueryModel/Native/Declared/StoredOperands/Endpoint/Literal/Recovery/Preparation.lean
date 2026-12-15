/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.Scan.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Constants.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Reset
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Workspace.Initialization
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Candidates.Prefix.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Output.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Selection.Seed
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Literal.PoolMax

/-! # Literal native preparations and transfers of a complete actual recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (oracles : OracleModel)

/-- The paid borrowed input and all five original modular-preparation coordinates. -/
lemma runtimeSetupEnvelope_eq_literal (source width : Nat) :
    let execution := recoveryLiteralModel oracles
    LatticeCandidateModularSetup.runtimeSetupEnvelope execution source width =
      ResourcePool.ofList (model := execution)
        [.classicalOperation (.residueEncoding .pack width),
          .classicalOperation (.wordResize source (width + 1)),
          .classicalOperation (.wordResize (width + 1) width),
          .classicalOperation (.wordUnary .decrement width),
          .classicalOperation (.wordUnary .shiftRight width)] +
        literalPower oracles width width := by
  dsimp only
  unfold LatticeCandidateModularSetup.runtimeSetupEnvelope
  rw [power_eq]
  all_goals rfl

/-- The four exact real initialization writes into the simultaneous quadratic scratch. -/
lemma quadraticInitialization_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let wide := LatticePairCandidateRecovery.Width N
    let center := wide + 1
    let factor := center + 1
    QuadraticScratchInitialization.eventEnvelope (model := recoveryLiteralModel oracles) N =
      ResourcePool.ofList (model := recoveryLiteralModel oracles)
        [.classicalOperation (.wordResize (q + 1) (center + center)),
          .classicalOperation (.wordBinary .bitXor factor),
          .classicalOperation (.wordUnary .increment factor),
          .classicalOperation (.wordBinary .bitXor factor)] := rfl

/-- Two measured words and eleven wide words are cleared on the existing pair path. -/
lemma pairReset_eq_literal (N : Nat) :
    let execution := recoveryLiteralModel oracles
    let measured := measurementBits N
    let wide := LatticePairCandidateRecovery.Width N
    LatticePairRecoveryReset.resetEventEnvelope (model := execution) N =
      ResourcePool.scale 2 (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordBinary .bitXor measured))) +
      ResourcePool.scale 11 (ResourcePool.singleton (model := execution)
        (.classicalOperation (.wordBinary .bitXor wide))) := by
  let execution := recoveryLiteralModel oracles
  let measured := measurementBits N
  let wide := LatticePairCandidateRecovery.Width N
  change ResourcePool.ofList
      (List.replicate 2 (.classicalOperation (model := execution) (.wordBinary .bitXor measured)) ++
        List.replicate 11 (.classicalOperation (model := execution) (.wordBinary .bitXor wide))) = _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_replicate, ResourcePool.ofList_replicate]

/-- Two native clears and one increment precede the original prescribed left shifts. -/
lemma loadConstants_eq_literal (m width : Nat) :
    ResourcePool.ofList
      (LatticeCandidateConstants.loadTrace (model := recoveryLiteralModel oracles) m width) =
      ResourcePool.ofList (model := recoveryLiteralModel oracles)
        [.classicalOperation (.wordBinary .bitXor width),
          .classicalOperation (.wordBinary .bitXor width),
          .classicalOperation (.wordUnary .increment width)] +
        ResourcePool.scale m (ResourcePool.singleton (model := recoveryLiteralModel oracles)
          (.classicalOperation (.wordUnary .shiftLeft width))) := by
  unfold LatticeCandidateConstants.loadTrace ClassicalRoutines.Word.PowerOfTwo.powerTrace
    ClassicalRoutines.Word.PowerOfTwo.shiftTrace
  rw [← List.append_assoc, ResourcePool.ofList_append, ResourcePool.ofList_replicate]
  all_goals rfl

/-- Preserve the original retained early factor and its two native decision coordinates. -/
lemma earlyFactor_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let factor := LatticePairCandidateRecovery.Width N + 1 + 1
    LatticeEarlyFactorSeed.eventEnvelope (model := recoveryLiteralModel oracles) N =
      ResourcePool.singleton (model := recoveryLiteralModel oracles)
        (.classicalOperation (.wordResize q factor)) +
        (ResourcePool.ofList (model := recoveryLiteralModel oracles)
          [.classicalOperation (.bit .not), .classicalOperation (.bit .and)] +
          ResourcePool.ofList (model := recoveryLiteralModel oracles)
            [.classicalOperation (.wordUnary .copy factor),
              .classicalOperation (.bit .copy)]) := rfl

/-- The actual retained option keeps its resized factor and native terminal packing. -/
lemma outputEvent_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let factor := LatticePairCandidateRecovery.Width N + 1 + 1
    LatticeBatchRecoveryOutput.eventEnvelope (model := recoveryLiteralModel oracles) N =
      ResourcePool.ofList (model := recoveryLiteralModel oracles)
        [.classicalOperation (.wordResize factor q),
          .classicalOperation (.nominalEncoding (.packOption q))] := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
