/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset.Input
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Support

/-!
# Actual call composition on the original structural input

The prefix and tail contracts describe the existing children. Their record
families are fixed before the input property, environment and joint state.
Support is transported through the prefix's real returned Store and every
actual reset outcome before the tail contract is used. No circuit or path
is constructed from an operator, support proof or mathematical witness.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
  {allowAllocation : Bool}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (layout : Layout encoding capacity ctx) (children : FixedChildren ctx services allowAllocation)
  (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (kind : Kind)

/-- Supported actual children compose through the full measured reset and chronological record. -/
lemma code_execute_supported_record
    (beforeRecord : Store ctx → Store ctx ×
      (beforeReset layout children stream width bounded kind).Path)
    (tailRecord : Store ctx → Store ctx ×
      (tail layout children stream width bounded kind).Path)
    (beforeOperator tailOperator : Store ctx → UnitaryOperator ctx.register)
    {shape : CShape} (input : CInputRef ctx shape)
    (outputsFree : ∀ index, (layout.results.output index).key ∉ input.storageKeys)
    (maskFree : layout.results.mask.key ∉ input.storageKeys)
    (beforeRead : ∀ store, (beforeRecord store).1.read input = store.read input)
    (property : CShape.Value shape → Prop)
    (environment : (Control.model services).Environment)
    (beforeEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (beforeReset layout children stream width bounded kind)
      beforeRecord beforeOperator environment)
    (tailEquation : Circuit.HasStoreUnitaryRecordOn
      (fun store => property (store.read input))
      (tail layout children stream width bounded kind)
      tailRecord tailOperator environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ∀ original, 0 < (state.block original).mass →
      property (original.1.read input)) :
    let prefixState :=
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (beforeOperator entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := beforeRecord entry.1
          (result.1, (entry.2.1, (entry.2.2, result.2))))
    let resetState := (reset (services := services) layout).execute
      environment Reference prefixState
    (code layout children stream width bounded kind).execute environment Reference state =
      (resetState.applyUnitary fun entry => UnitaryOperator.prodTensor
        (tailOperator entry.1) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
          let result := tailRecord entry.1
          (result.1, (entry.2.1,
            (entry.2.2.1.1, (entry.2.2.1.2, (entry.2.2.2, result.2)))))) := by
  have preserves : ∀ store, property (store.read input) →
      property ((beforeRecord store).1.read input) := by
    intro store proper
    exact Eq.mp (congrArg property (beforeRead store).symm) proper
  have prefixSupported := beforeEquation.output_supported
    (after := fun store => property (store.read input)) preserves Reference state supported
  have resetSupported := reset_input_supported layout input outputsFree maskFree property
    environment Reference
    ((beforeReset layout children stream width bounded kind).execute environment Reference state)
    prefixSupported
  have head := beforeEquation Reference state supported
  have last := tailEquation Reference
    ((reset (services := services) layout).execute environment Reference
      ((beforeReset layout children stream width bounded kind).execute environment Reference state))
    resetSupported
  unfold Circuit.ExecutesStoreUnitaryRecord at head last
  dsimp only
  rw [code_execute, last, head]
  simp only [State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
