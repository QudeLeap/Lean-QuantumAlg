/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Support
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Seed
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Input.Retained
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Readiness

/-! # The real calibration current Store is the actual admitted source for sampling -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution RetryController

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry}
    (source : KnownOrderProblem G) {ctx : RuntimeCtx .quantum}

local notation "m" => Geometry.model geometry G
local notation "n" => Geometry.orderWidth geometry
local notation "t" => Geometry.phaseWidth geometry

/-- The actual controller maintains the supplied order and prepared zero seed, and installs
exactly the count read by the subsequent physical and recovery selectors. -/
lemma retryInto_ready (nontrivial : source.order ≠ 1) (inputs : Inputs geometry G ctx)
    (noBorrowedQuantum : ctx.borrowedQuantumWires = [])
    (orderRef : CStorageRef ctx (.unsignedWord (n + 1)))
    (usesOrder : inputs.order = .storage orderRef) (borrowed : orderRef.role = .borrowedInput)
    (retry : Frame ctx n t) (distinct : retry.keys.Nodup)
    (reads : RetryReads ctx (countBits n))
    (usesCount : reads.count = .storage retry.count.toCStorageRef)
    (environment : (m).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History)) (normalized : state.IsNormalized)
    (initial : BasisSeeded.Holds ctx.quantumLayout.zeroLabel state)
    (admitted : ∀ row, 0 < (state.block row).mass → inputs.Matches row.1 source) :
    let calibrate := RetryController.into (model := m) inputs.order retry
    SamplingReadyN (G := G) (geometry := geometry) inputs.order source.order reads
      (cappedRetryCount source.order n t) (calibrate.execute environment Reference state) := by
  let calibrate := RetryController.into (model := m) inputs.order retry
  let next := calibrate.execute environment Reference state
  have seeded : BasisSeeded.Holds ctx.quantumLayout.zeroLabel next :=
    retry_into_seeded inputs.order retry environment state ctx.quantumLayout.zeroLabel
      initial normalized
  have count : fixedCount (model := m) reads next (cappedRetryCount source.order n t) := by
    have actual := paidCount_supported (geometry := geometry) (G := G) inputs source nontrivial
      retry distinct environment Reference state admitted
    intro row live
    change (row.1.read reads.count).toNat = cappedRetryCount source.order n t
    rw [usesCount]
    exact actual row live
  have order : ∀ row, 0 < (next.block row).mass →
      (row.1.read inputs.order).toNat = source.order := by
    have inherited := execute_keeps_borrowed_read calibrate environment noBorrowedQuantum
      orderRef borrowed (fun value => value.toNat = source.order) Reference state
      (fun row live => by
        rw [← usesOrder]
        exact (admitted row live).order_eq)
    simpa only [usesOrder] using inherited
  exact ⟨count, order, seeded⟩

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
