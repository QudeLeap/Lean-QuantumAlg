/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime.Record

/-! # Reference naturality of the complete actual paid table constructor

The existing runtime interpreter equation retains its complete record map.
The mathematical modulus only indexes that original record and does not enter
the runtime constructor. No actual Store modulus or table value is restricted
[dW19, qcnotes.tex:5381,5405].
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame

noncomputable section

open Execution ClassicalAlgorithms.Modular

variable {gates : GateModel} {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width window : Nat}

/-- The real full runtime record map retains every untouched-reference coherence. -/
private lemma runtimeCircuit_reference_natural
    (table : TableFrame ctx width (2 ^ window)) (spec : ModulusSpec width)
    (environment : (ExecutionModel.quantum gates oracles BitWord.model services).Environment) :
    ReferenceNatural
      (table.runtimeCircuit (model := .quantum gates oracles BitWord.model services))
      environment := by
  intro Reference operator History _ state
  rw [table.runtimeCircuit_execute (model := .quantum gates oracles BitWord.model services)
      spec environment Reference (History := History)
        (state.applyUnitary (fun _ =>
          UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator)),
    table.runtimeCircuit_execute (model := .quantum gates oracles BitWord.model services)
      spec environment Reference (History := History) state]
  exact classical_unitary _ _ _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.TableFrame
