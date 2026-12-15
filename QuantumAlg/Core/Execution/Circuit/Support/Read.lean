/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State.Support

/-! # Supported classical reads through actual circuit sequencing -/

namespace QuantumAlg.Execution

noncomputable section

/-- Every positive execution block satisfies the predicate on the same typed read. -/
private def ReadSupport {kind : ProblemKind} {ctx : RuntimeCtx kind} {Reference : Register}
    {History : Type} [Fintype History] {shape : CShape} (state : State ctx Reference History)
    (read : CInputRef ctx shape) (valid : shape.Value → Prop) : Prop :=
  ∀ returned, 0 < (state.block returned).mass → valid (returned.1.read read)

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}
  (environment : model.Environment) {shape : CShape}
  (read : CInputRef ctx shape) (valid : shape.Value → Prop)

/-- A circuit preserves support for a typed read on every incoming history and reference. -/
private def CircuitReadSupport (code : Circuit model ctx ctx allowAllocation) : Prop :=
  ∀ (Reference : Register) (History : Type) [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)),
    ReadSupport state read valid →
      ReadSupport (code.execute environment Reference state) read valid

/-- The actual sequential history grouping preserves the Store read of each supported block. -/
private lemma circuit_seq_read_support
    (head tail : Circuit model ctx ctx allowAllocation)
    (headRead : CircuitReadSupport environment read valid head)
    (tailRead : CircuitReadSupport environment read valid tail) :
    CircuitReadSupport environment read valid (head.seq tail) := by
  intro R H _ state supported returned positive
  rw [Circuit.execute_seq] at positive
  exact State.supported_store_mapHistory
    (tail.execute environment R (head.execute environment R state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    (fun store => valid (store.read read))
    (tailRead R (H × head.Path) _ (headRead R H state supported)) returned positive

end

end QuantumAlg.Execution
