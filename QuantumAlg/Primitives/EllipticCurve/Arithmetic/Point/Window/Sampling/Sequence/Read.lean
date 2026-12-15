/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence

/-! # A supported classical predicate survives any finite sequence of measured windows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} {total : Nat}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)
  (step : WindowIndex total → WindowCircuit ctx operations services)
  (property : Store ctx → Prop)

private def keepsStoreProperty (code : WindowCircuit ctx operations services) : Prop :=
  ∀ (R : Register) (H : Type) [Fintype H]
    (state : State ctx R (services.HiddenState × H)),
    (∀ item, 0 < (state.block item).mass → property item.1) →
    ∀ item, 0 < ((code.execute environment R state).block item).mass → property item.1

private lemma sequenceCode_keeps_property
    (kept : ∀ index, keepsStoreProperty environment property (step index))
    (indices : List (WindowIndex total)) :
    keepsStoreProperty environment property (sequenceCode step indices) := by
  induction indices with
  | nil =>
    rw [sequenceCode]
    intro R H _ state previous entry live
    rcases entry with ⟨store, hidden, before, ⟨⟩⟩
    rw [Circuit.execute_id_block] at live
    exact previous (store, hidden, before) live
  | cons head tail ih =>
    intro R H _ state previous
    let first := step head
    exact Circuit.supported_store_seq environment first (sequenceCode step tail) R state
      property (ih R (H × first.Path) (first.execute environment R state)
        (kept head R H state previous))

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
