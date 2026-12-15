/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Attempts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool.Checks

/-! # Independent native event budgets for paid finite-cyclic recovery -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "native" => geometry.model G
local notation "n" => geometry.orderWidth
local notation "t" => geometry.phaseWidth

/-- The recovery ledger contains every comparison, candidate attempt, service call
and final pack. -/
def recoveryPool (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (countWidth slots : Nat) : ResourcePool (geometry.model G) :=
  slots • (slotComparisonEnvelope (geometry.model G) countWidth +
    recoveryAttemptPool geometry G) + operationPool (geometry.model G) (.nominalEncoding
      (.packOption geometry.phaseWidth))

/-- The fixed recovery ledger dominates every stored path, including unsupported choices. -/
lemma recover_pool_le {countWidth : Nat} (inputs : Inputs geometry G ctx)
    (reads : RetryReads ctx countWidth) (slots : Nat)
    (samples : Fin slots → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord t)))
    (path : (recover inputs reads slots samples output).Path) :
    (recover inputs reads slots samples output).resourcePool path ≤
      recoveryPool geometry G countWidth slots := by
  unfold recover withCells
  refine withCellsFrom_pool_le (model := native) (Transport.id ctx) (selectorShapes t)
    (fun cells _ transport _ =>
      let selection := selectorRefs cells
      (selectedSampling (model := native) (liftRetryReads reads transport) slots Fin.val
        (fun slot => recoverSample (liftInputs inputs transport)
          (transport.liftInput (samples slot)) selection)).seq
        (BitWord.instruction (execution := native)
          (selectionPack selection (transport.liftWrite output))))
    (recoveryPool geometry G countWidth slots) ?_ path
  intro inner cells distinct move separated chosen
  let selection := selectorRefs cells
  let inside := liftInputs inputs move
  let comparators := liftRetryReads reads move
  let attempt (slot : Fin slots) :=
    recoverSample inside (move.liftInput (samples slot)) selection
  let sample := selectedSampling (model := native) comparators slots Fin.val attempt
  let pack := selectionPack selection (move.liftWrite output)
  let finish := BitWord.instruction (execution := native) pack
  have each (slot : Fin slots) (arm : (attempt slot).Path) :
      (attempt slot).resourcePool arm ≤ recoveryAttemptPool geometry G :=
    recoverSample_pool_le inside (move.liftInput (samples slot)) selection arm
  have sampleBound : sample.resourcePool chosen.1 ≤
      slots • (slotComparisonEnvelope native countWidth + recoveryAttemptPool geometry G) :=
    selectedSampling_pool_le (model := native) comparators slots Fin.val attempt
      (recoveryAttemptPool geometry G) each chosen.1
  have packBound : finish.resourcePool chosen.2 ≤ operationPool native pack.label :=
    (instruction_pool_eq (model := native) pack chosen.2).le
  exact seq_pool_le sample finish chosen sampleBound packBound

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
