/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Load
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-! # The paid mask-copy loop emits only classical operations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskLoad

open Execution

noncomputable section

private lemma forRange_count_zero {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (event : Resource.Event model) (count : Nat)
    (step : Fin count → Circuit model ctx ctx false)
    (stepZero : ∀ index path, ResourcePool.count event ((step index).resourcePool path) = 0)
    (path : (Circuit.forRange count step).Path) :
    ResourcePool.count event ((Circuit.forRange count step).resourcePool path) = 0 := by
  induction count with
  | zero => rfl
  | succ prior ih =>
      change ((step 0).seq (Circuit.forRange prior fun index => step index.succ)).Path at path
      change ResourcePool.count event (ResourcePool.ofList ((step 0).eventTrace path.1 ++
        (Circuit.forRange prior (fun index => step index.succ)).eventTrace path.2)) = 0
      rw [ResourcePool.ofList_append, ResourcePool.count_add]
      change ResourcePool.count event ((step 0).resourcePool path.1) +
        ResourcePool.count event ((Circuit.forRange prior fun index => step index.succ).resourcePool
          path.2) = 0
      rw [stepZero 0 path.1, ih _ (fun index => stepZero index.succ) path.2]

/-- Real word extraction and copies contribute no events outside the classical operation catalog. -/
lemma count_zero_of_nonclassical {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    {services : ClassicalOracleModel} {width : Nat}
    (source : CInputRef ctx (.unsignedWord width)) (output : Fin width → CWriteRef ctx .bit)
    (event : Resource.Event (Model oracles services))
    (excluded : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (code (oracles := oracles) (services := services) source output).Path) :
    ResourcePool.count event ((code source output).resourcePool path) = 0 := by
  apply forRange_count_zero
  intro index selected
  change ResourcePool.count event (ResourcePool.singleton (.classicalOperation _)) = 0
  exact ResourcePool.count_singleton_of_ne (excluded _) 1

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskLoad
