/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Sequence
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # The fixed paid retry loop preserves a property of every positive Store record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Sampling.Recovery

noncomputable section

open Execution

private def SupportedStores {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} {H : Type} [Fintype H] (property : Store ctx → Prop)
    (state : State ctx R (model.HiddenState × H)) : Prop :=
  ∀ entry, 0 < (state.block entry).mass → property entry.1

private lemma supported_stores_repeat {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {R : Register} (environment : model.Environment) (attempt : Circuit model ctx ctx)
    (property : Store ctx → Prop)
    (keeps : ∀ (H : Type) [Fintype H] (state : State ctx R (model.HiddenState × H)),
      SupportedStores property state → SupportedStores property (attempt.execute environment R
        state))
    (count : Nat) {H : Type} [Fintype H]
    (state : State ctx R (model.HiddenState × H)) (ready : SupportedStores property state) :
    SupportedStores property
      ((Circuit.forRange count (fun _ => attempt)).execute environment R state) := by
  induction count generalizing H with
  | zero =>
    intro returned positive
    obtain ⟨store, hidden, history, ⟨⟩⟩ := returned
    have same := Circuit.execute_id_block (allowAllocation := true) (model := model) (ctx := ctx)
      (Reference := R) environment state store hidden history
    exact ready (store, hidden, history) (same ▸ positive)
  | succ count inductionHypothesis =>
    let next := attempt.execute environment R state
    have after := keeps H state ready
    let tail := Circuit.forRange count (fun _ => attempt)
    have rest := inductionHypothesis next after
    exact Circuit.supported_store_seq environment attempt tail R state property rest

end

end Point.Window.Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
