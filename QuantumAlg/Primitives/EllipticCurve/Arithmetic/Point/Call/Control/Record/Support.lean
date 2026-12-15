/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Record
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-!
# Supported records of the actual native control envelope

The two native transfers retain every classical Store. A supported child
therefore receives the same original support, and its actual returned Store
and complete chronological path pass through the final transfer unchanged.
The existing control record and operator are reused without another executor.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control

noncomputable section

open Execution
open MeasuredUncompute.Recompute

variable (capacity : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (placement : Placement capacity ctx)

private lemma native_supported
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (allowed : Store ctx → Prop) (environment : (model services).Environment) :
    Circuit.HasStoreUnitaryRecordOn allowed
      (native (services := services) (allowAllocation := allowAllocation)
        capacity placement program)
      (Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
        (placed capacity placement program))
      (fun _ => (placed capacity placement program).matrix environment.quantum) environment := by
  intro Reference History historyFinite state _
  exact (Hybrid.native_hasRecord (services := services) (allowAllocation := allowAllocation)
    (placed capacity placement program) environment Reference state).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)

variable (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
  (body : Circuit (model services) ctx ctx allowAllocation)
  (bodyRecord : Store ctx → Store ctx × body.Path)
  (bodyOperator : Store ctx → UnitaryOperator ctx.register)
  (environment : (model services).Environment) (allowed : Store ctx → Prop)

/-- The original supported child composes with both actual transfers on every joint CQ input. -/
lemma code_hasStoreUnitaryRecordOn
    (actual : Circuit.HasStoreUnitaryRecordOn allowed body bodyRecord bodyOperator environment) :
    Circuit.HasStoreUnitaryRecordOn allowed
      (code capacity stream width bounded placement mode body)
      (record capacity stream width bounded placement mode body bodyRecord)
      (operator capacity stream width bounded placement mode bodyOperator environment)
      environment := by
  let beforeCode : Circuit (model services) ctx ctx allowAllocation :=
    native capacity placement (before capacity stream width bounded mode)
  let afterCode : Circuit (model services) ctx ctx allowAllocation :=
    native capacity placement (after capacity stream width bounded mode)
  let beforeRecord : Store ctx → Store ctx × beforeCode.Path :=
    Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (before capacity stream width bounded mode))
  let afterRecord : Store ctx → Store ctx × afterCode.Path :=
    Hybrid.nativeRecord (services := services) (allowAllocation := allowAllocation)
      (placed capacity placement (after capacity stream width bounded mode))
  let beforeOperator : Store ctx → UnitaryOperator ctx.register := fun _ =>
    (placed capacity placement (before capacity stream width bounded mode)).matrix
      environment.quantum
  let afterOperator : Store ctx → UnitaryOperator ctx.register := fun _ =>
    (placed capacity placement (after capacity stream width bounded mode)).matrix
      environment.quantum
  have beforeEquation : Circuit.HasStoreUnitaryRecordOn allowed
      beforeCode beforeRecord beforeOperator environment :=
    native_supported capacity placement (before capacity stream width bounded mode)
      allowed environment
  have afterEquation : Circuit.HasStoreUnitaryRecordOn (fun _ => True)
      afterCode afterRecord afterOperator environment :=
    native_supported capacity placement (after capacity stream width bounded mode)
      (fun _ => True) environment
  have tail := Circuit.HasStoreUnitaryRecordOn.seq body afterCode bodyRecord afterRecord
    bodyOperator afterOperator environment allowed (fun _ => True)
    actual afterEquation (fun _ _ => True.intro)
  have complete := Circuit.HasStoreUnitaryRecordOn.seq beforeCode (body.seq afterCode)
    beforeRecord (Circuit.sequenceStoreRecord body afterCode bodyRecord afterRecord)
    beforeOperator (fun store => afterOperator (bodyRecord store).1 * bodyOperator store)
    environment allowed allowed beforeEquation tail (fun _ proper => proper)
  exact complete

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
