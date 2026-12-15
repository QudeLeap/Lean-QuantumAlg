/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Execution

/-! # Complete CQ transport along actual circuit syntax equality. -/

/-! # Exact execution and complete matrix-family transport along actual circuit syntax equality.

The dependent family includes the returned Store, hidden state, all incoming history and the
whole actual code.Path. The allocation flag is preserved, including the real false-permission
child. No outcome is erased or assigned a new enumeration.
-/

namespace QuantumAlg.Execution.Instrument.CQ
noncomputable section

def transportCodeBlocks {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} {code target : Circuit model ctx ctx allowAllocation}
    (sameCode : code = target) (Reference : Register) {History : Type}
    (blocks : (Store ctx × (model.HiddenState × (History × code.Path))) →
      HilbertOperator (ctx.register.prod Reference)) :
    (Store ctx × (model.HiddenState × (History × target.Path))) →
      HilbertOperator (ctx.register.prod Reference) :=
  sameCode ▸ blocks

lemma execute_blocks_transport_code {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {allowAllocation : Bool} {code target : Circuit model ctx ctx allowAllocation}
    (sameCode : code = target) (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (blocks : (Store ctx × (model.HiddenState × (History × code.Path))) →
      HilbertOperator (ctx.register.prod Reference))
    (actual : (fun result => ((code.execute environment Reference state).block result).matrix) =
      blocks) :
    (fun result => ((target.execute environment Reference state).block result).matrix) =
      transportCodeBlocks sameCode Reference blocks := by
  cases sameCode
  exact actual

end
end QuantumAlg.Execution.Instrument.CQ
