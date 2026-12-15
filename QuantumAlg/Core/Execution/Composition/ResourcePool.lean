module
import all QuantumAlg.Core.Base.Accounting.ResourcePool

/-! # Complete native trace composition around one preparation and its paid tail.

The native labels, independent allowance and every scalar multiplicity remain abstract.
No circuit, source state, event projection or instance replacement enters this arithmetic law.
-/

namespace QuantumAlg.ResourcePool
noncomputable section

lemma ofList_preparation_tail_bound {model : ExecutionModel}
    (before after : List (Resource.Event model)) (allowance : ResourcePool model)
    (prepared copied selected : Nat) (prepareEvent copyEvent gateEvent : Resource.Event model)
    (beforeBound : ResourcePool.ofList before ≤ allowance)
    (afterPool : ResourcePool.ofList after = copied • ResourcePool.singleton copyEvent +
      selected • ResourcePool.singleton gateEvent) :
    ResourcePool.ofList (before ++ (List.replicate prepared prepareEvent ++ after)) ≤
      allowance + (prepared • ResourcePool.singleton prepareEvent +
        (copied • ResourcePool.singleton copyEvent +
          selected • ResourcePool.singleton gateEvent)) := by
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    ResourcePool.ofList_replicate, afterPool]
  exact ResourcePool.add_mono beforeBound (le_refl _)

end
end QuantumAlg.ResourcePool

/-! # Fixed native gate allowances from the same actual complete resource bound.

All pools, native labels and scalar multiplicities are independent abstract data. The
argument proves scalar monotonicity and its complete pool composition without circuit types.
-/

namespace QuantumAlg.ResourcePool
noncomputable section

lemma fixed_gate_allowance_bound {model : ExecutionModel}
    (actual allowance : ResourcePool model) (prepared copied selected limit : Nat)
    (prepareEvent copyEvent gateEvent : Resource.Event model)
    (bounded : actual ≤ allowance + (prepared • ResourcePool.singleton prepareEvent +
      (copied • ResourcePool.singleton copyEvent + selected • ResourcePool.singleton gateEvent)))
    (selected_le : selected ≤ limit) :
    actual ≤ allowance + (prepared • ResourcePool.singleton prepareEvent +
      (copied • ResourcePool.singleton copyEvent + limit • ResourcePool.singleton gateEvent)) := by
  have gates : selected • ResourcePool.singleton gateEvent ≤
      limit • ResourcePool.singleton gateEvent := by
    apply ResourcePool.le_iff_count.mpr
    intro event
    rw [ResourcePool.count_nsmul, ResourcePool.count_nsmul]
    exact Nat.mul_le_mul_right _ selected_le
  exact bounded.trans (ResourcePool.add_mono (le_refl _)
    (ResourcePool.add_mono (le_refl _) (ResourcePool.add_mono (le_refl _) gates)))

end
end QuantumAlg.ResourcePool
