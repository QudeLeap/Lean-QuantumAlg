/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Pool
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry

/-! # Absence from the independent recovery allowance excludes that recovery event -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

private lemma recover_count_zero_of_absence {countWidth : Nat}
    (inputs : Inputs geometry G ctx) (reads : RetryReads ctx countWidth) (slots : Nat)
    (samples : Fin slots → CInputRef ctx (sampleShape geometry))
    (output : CWriteRef ctx (.option (.unsignedWord geometry.phaseWidth)))
    (event : Resource.Event (geometry.model G))
    (absent : event ∉ recoveryPool geometry G countWidth slots)
    (path : (recover inputs reads slots samples output).Path) :
    ResourcePool.count event
      ((recover inputs reads slots samples output).resourcePool path) = 0 := by
  have bounded := recover_pool_le inputs reads slots samples output path
  have available := ResourcePool.le_iff_count.mp bounded event
  have zero : ResourcePool.count event (recoveryPool geometry G countWidth slots) = 0 :=
    Multiset.count_eq_zero.mpr absent
  exact Nat.eq_zero_of_le_zero (available.trans_eq zero)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
