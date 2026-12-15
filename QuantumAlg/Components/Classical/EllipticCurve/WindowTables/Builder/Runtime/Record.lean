/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Record

/-!
# Complete actual records of runtime table construction

The mathematical field specification only indexes the existing interpreter
record. It does not enter the program constructor. The original full Store,
service state, path, incoming history and arbitrary Reference are preserved.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

open Execution Modular.NativePower ClassicalAlgorithms.Modular

namespace TableFrame

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width window : Nat}
  (table : TableFrame ctx width (2 ^ window))

local instance {A : Type} : DecidableEq A := Classical.decEq A

/-- The same full actual record, now typed by the runtime-only constructor. -/
def runtimeRecord (spec : ModulusSpec width) (environment : model.Environment) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (table.runtimeCircuit (model := model)).Path :=
  table.circuitRecord spec environment

/-- Actual execution preserves the entire Store, HiddenState, History and Reference record. -/
lemma runtimeCircuit_execute (spec : ModulusSpec width) (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (table.runtimeCircuit (model := model)).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := table.runtimeRecord spec environment (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  table.tableCircuit_execute spec environment Reference state

/-- The runtime interface returns the same complete chronological Store and hidden state. -/
lemma runtimeRecord_state (spec : ModulusSpec width) (environment : model.Environment)
    (before : Store ctx × model.HiddenState) :
    (table.runtimeRecord spec environment before).1 =
      (table.circuitRecord spec environment before).1 := rfl

end TableFrame

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables
