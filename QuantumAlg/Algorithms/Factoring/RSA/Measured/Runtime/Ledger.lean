/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.ClassicalPool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool

/-! # Complete independent native ledger of the actual RSA execution -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

private lemma eventLedger_singleton (event : Resource.Event Model) :
    ResourcePool.ofList [event] =
      classicalLedger [event] +
        ResourcePool.ofList ([event].filter Circuit.keepQuantumEvent) := by
  cases event with
  | classicalQuery impossible => exact nomatch impossible
  | classicalOperation _ => rfl
  | gate _ => rfl
  | oracle _ => rfl
  | preparation _ => rfl
  | measurement _ => rfl

private lemma eventLedger_decompose (events : List (Resource.Event Model)) :
    ResourcePool.ofList events =
      classicalLedger events +
        ResourcePool.ofList (events.filter Circuit.keepQuantumEvent) := by
  induction events with
  | nil => rfl
  | cons event rest earlier =>
      change ResourcePool.ofList ([event] ++ rest) = classicalLedger ([event] ++ rest) +
        ResourcePool.ofList (([event] ++ rest).filter Circuit.keepQuantumEvent)
      rw [ResourcePool.ofList_append, classicalLedger_append, List.filter_append,
        ResourcePool.ofList_append, eventLedger_singleton event, earlier]
      ac_rfl

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- The zero program has no events; positive batches pay each independent native coordinate. -/
def runEventBudget (N : Nat) : Nat → ResourcePool Model
  | 0 => 0
  | later + 1 => runClassicalBudget N (later + 1) + positiveQuantumBudget N (later + 1)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (environment : Model.Environment)

/-- Every actual supported path respects the finite coordinatewise native allowance. -/
lemma run_supported_eventPool_le (specification : Input N) (count : Nat)
    (wide : 5 ≤ arithmeticBits N) (odd : Odd N) {Reference : Register}
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (path : (run base noQuantum N modulus specification count).code.Path)
    (supported : (run base noQuantum N modulus specification count).Supports
      environment Reference state path) :
    (run base noQuantum N modulus specification count).code.resourcePool path ≤
      runEventBudget N count := by
  cases count with
  | zero =>
      let selected : (NativeRetryEmpty.code base N).Path := path
      exact (NativeRetryEmpty.code_pool base N selected).le
  | succ later =>
      let code := (positiveRun base noQuantum N modulus specification later).code
      let selected : code.Path := path
      have classicalBound := run_supported_classicalLedger_le base noQuantum N modulus environment
        (by omega) specification (later + 1) state path supported
      have quantumBound := positive_supported_odd_pool_le base noQuantum N modulus specification
        environment wide odd later state admitted selected supported
      have split := eventLedger_decompose (code.eventTrace selected)
      exact split.trans_le (add_le_add classicalBound quantumBound)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
