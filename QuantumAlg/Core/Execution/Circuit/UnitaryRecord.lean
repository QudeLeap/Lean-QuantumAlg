/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Base.Tensor.Certified

/-!
# Complete execution with a fixed actual record and unitary

This proposition names the existing execution equality. It retains the complete
Store, service state, incoming History, actual circuit Path and arbitrary external
Reference, including every subnormalized density block. It neither creates an
execution function nor assumes initialization, normalization or factorization.
-/

namespace QuantumAlg.Circuit

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- The actual circuit records every real path and applies the unitary selected on its Store. -/
def ExecutesStoreUnitaryRecord (body : Circuit model ctx ctx allowAllocation)
    (actualRecord : Store ctx → Store ctx × body.Path)
    (operator : Store ctx → UnitaryOperator ctx.register) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) : Prop :=
  body.execute environment Reference state =
    (state.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
      (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
        let actual := actualRecord entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2))))

/-- The actual circuit executes the stated constant unitary and records its complete real path. -/
def ExecutesUnitaryRecord (body : Circuit model ctx ctx allowAllocation)
    (actualRecord : Store ctx → Store ctx × body.Path)
    (expected : UnitaryOperator ctx.register) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) : Prop :=
  ExecutesStoreUnitaryRecord body actualRecord (fun _ => expected) environment Reference state

end

end QuantumAlg.Circuit
