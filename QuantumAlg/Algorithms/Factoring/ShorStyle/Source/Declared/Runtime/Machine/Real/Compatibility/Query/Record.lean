/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Compatibility.Selected

/-!
# The original selected record recovered from the physical Shor query

The query path records its base. The actual unchanged output Store
supplies the complete original parameter, including its factor tag and
payload, under the same service history and external Reference.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {N : Nat} {ctx : RuntimeCtx .quantum}

private abbrev PhysicalEntry (History : Type) (path : Type) :=
  Store ctx × ((Runtime.executionModel N).HiddenState × (History × path))

private abbrev ParameterEntry (History : Type) :=
  PhysicalEntry (ctx := ctx) (N := N) History ((ParameterShape (modulusBits N)).Value × Unit)

private def recordParameter {History : Type} {Path : Type}
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (entry : PhysicalEntry (ctx := ctx) (N := N) History Path) :
    ParameterEntry (ctx := ctx) (N := N) History :=
  (entry.1, (entry.2.1, (entry.2.2.1, (entry.1.read parameter, ()))))

/-- The physical query recovers the entire historical weighted output record from its Store. -/
lemma original_parameter_record (same : ctx.quantumWires = (Runtime.layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N)))
    (environment : (Runtime.executionModel N).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference ((Runtime.executionModel N).HiddenState × History)) :
    let wires := originalBankWires same
    let input := CInputRef.first parameter
    ((code wires input).execute environment Reference state).mapClassical
      (recordParameter parameter) =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((Runtime.member N same (entry.1.read parameter)).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          (entry.1, (entry.2.1, (entry.2.2, (entry.1.read parameter, ()))))) := by
  let wires := originalBankWires same
  let input := CInputRef.first parameter
  have observed := code_record wires input environment Reference state (fun _ _ => trivial)
  let target := fun (store : Store ctx) => (Runtime.member N same (store.read parameter)).matrix
    environment.quantum
  have operatorLaw : operator wires input environment = target :=
    funext (original_parameter_operator same parameter environment)
  unfold Circuit.ExecutesStoreUnitaryRecord at observed
  change ((code wires input).execute environment Reference state).mapClassical
    (recordParameter parameter) = _
  let decision : DecidableEq (ParameterEntry (ctx := ctx) (N := N) History) := Classical.decEq _
  rewrite [observed, ExecutionState.executionState_mapClassical_comp_instances
    (result := decision), operatorLaw]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityQuery
