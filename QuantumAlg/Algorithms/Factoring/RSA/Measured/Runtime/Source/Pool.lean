/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Events
import all QuantumAlg.Core.Execution.Circuit.Support.Pool

/-! # The actual borrowed-modulus sampler emits only native classical coordinates -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime.Source

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShorStyle.Canonical.Sampler

variable {ctx : RuntimeCtx .quantum} (N : Nat)
  (modulus : CInputRef ctx (.unsignedWord (arithmeticBits N + 1)))
  (output : CWriteRef ctx (ParameterShape N))

/-- Every actual sampled source path contains no quantum event, including measurement. -/
lemma draw_quantumPool_zero (destination : CWriteRef ctx (.bits (residueSamplingBits N)))
    (path : (draw N modulus output destination).Path) :
    Circuit.projectedPool Circuit.keepQuantumEvent (draw N modulus output destination) path =
      0 := by
  apply Circuit.projectedPool_eq_zero_of_weight Circuit.keepQuantumEvent _ _ (drawEnvelope N)
    (draw_pool_le N modulus output destination path)
  apply ResourcePool.weightedCount_eq_zero_of_mem
  intro event present
  cases event with
  | classicalOperation _ | classicalQuery _ => rfl
  | gate coordinate =>
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
        (drawEnvelope_count_eq_zero N (.gate coordinate) (fun _ => by simp)))
  | oracle coordinate =>
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
        (drawEnvelope_count_eq_zero N (.oracle coordinate) (fun _ => by simp)))
  | preparation dimension =>
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
        (drawEnvelope_count_eq_zero N (.preparation dimension) (fun _ => by simp)))
  | measurement dimension =>
      exact False.elim ((Nat.ne_of_gt (Multiset.count_pos.mpr present))
        (drawEnvelope_count_eq_zero N (.measurement dimension) (fun _ => by simp)))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime.Source
