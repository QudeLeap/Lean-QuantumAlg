/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary

/-!
# Exact records and operators for the existing whole-program source and pure core stages

Source stages retain all actual copies and scratch clears in either fresh
direction. Only the original pure native paired core uses a native adjoint.
These mathematical records never construct a circuit from stored data.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- Actual supplied-scratch records of the already stored complete source stage. -/
def sourceRecord (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) (store : Store ctx) :
    Store ctx × (sourceCode (services := services)
      role within sameWires refs scratch backwards body).Path :=
  StoredNative.record (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
    (directed role within backwards body) store

/-- Actual original-p source reads determine the mathematical action of that fixed stage. -/
def sourceOperator (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1))) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator ctx.register :=
  StoredNative.operator (allowAllocation := false) (services := services)
    (QubitLayout.canonical _) sameWires (Runtime.modulusInputs refs.input) scratch
    (directed role within backwards body) store environment

/-- The existing full source CQ equation in the record/operator notation used for composition. -/
lemma whole_source_execute (backwards : Bool)
    (body : List (StoredNative.Chunk (SharedEEA.encoding width) (w + 1)))
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (sourceCode (services := services) role within sameWires refs scratch backwards body).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (sourceOperator (services := services) role within sameWires refs scratch backwards body
          entry.1 environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := sourceRecord (services := services)
              role within sameWires refs scratch backwards body entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  whole_source_code_execute role within sameWires refs scratch backwards body
    environment Reference state

/-- The pure native core leaves Store unchanged and records its actual unit path. -/
def coreRecord (backwards : Bool) (store : Store ctx) :
    Store ctx × (coreCode (services := services) role within sameWires backwards).Path :=
  (store, ())

/-- Only the exact original pure native core is adjointed for the backward direction. -/
def coreOperator (backwards : Bool) (environment : OracleModel.empty.Interpretation) :
    UnitaryOperator ctx.register :=
  let native := match role with
    | .normal => Runtime.normalBody within
    | .reuse => Runtime.reuseBody within
  let actual := if backwards then native.dagger (AlgorithmGate.oracleFreeAdjoints .empty)
    else native
  (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
    ctx.quantumLayout sameWires actual).matrix environment

/-- The actual pure core preserves the full old joint classical state and arbitrary Reference. -/
lemma whole_core_execute (backwards : Bool)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (coreCode (services := services) role within sameWires backwards).execute
        environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        (coreOperator role within sameWires backwards environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let actual := coreRecord (services := services) role within sameWires backwards entry.1
          (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  let native := match role with
    | .normal => Runtime.normalBody within
    | .reuse => Runtime.reuseBody within
  let actual := if backwards then native.dagger (AlgorithmGate.oracleFreeAdjoints .empty)
    else native
  exact (Circuit.execute_unitary environment state
    (unitaryOfEqualWires (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum
      ctx.quantumLayout sameWires actual)).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
